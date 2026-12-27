import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30419 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918836583665713180) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 1103473178103300116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 891809487940616214) (lf 1679437) (lf 1679437)) (lf 3293455)) (node (node (lf 221195) (lf 136352865026092) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1130517866685792292) (lf 3154468903) (lf 3154468903)) (node (lf 135254830104774) (lf 7453277329477995986980) (lf 135254830104774) (lf 135254830104774)) (lf 3285391)) (node (node (lf 12013707411) (lf 1026932877709377594) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261784) (lf 6493884492663606050824) (lf 136352328261784) (lf 136352328261784)) (lf 1099008066820260036) (lf 1008906381418037302)) (node (node (lf 2214830093) (lf 1117012568583127124) (lf 2214830093) (lf 2214830093)) (node (lf 14161633475) (lf 7010483400919983849484) (lf 14161633475) (lf 14161633475)) (lf 1859763) (lf 16644882571))) (node (node (node (lf 1138823) (lf 119860189937692) (lf 1138823) (lf 1138823)) (node (lf 401445) (lf 137999446966294) (lf 401445) (lf 401445)) (node (lf 1695823) (lf 6493992588950267789338) (lf 1695823) (lf 1695823)) (lf 3244321)) (node (node (lf 918828891648401546) (lf 16644636724) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 1130511270018580522) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1126020317460381850) (lf 909818390100131878) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 954846692946640920)) (node (node (lf 116558232961156) (lf 136354878406714) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 828750301493461000) (lf 35738356244535) (lf 35738356244535)) (lf 1108016365720617126) (lf 1053944574500093959)) (node (node (lf 14966579355) (lf 136354878668890) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 999876089399148556) (lf 125907840311429) (lf 125907840311429)) (lf 136905708437688) (lf 6863008534118911098904))) (node (node (node (lf 1409392645) (lf 116556688949276) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 1130494776270176282) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 909811793030365210) (lf 14966972619) (lf 14966972619)) (lf 3391803)) (node (node (lf 1433735) (lf 1026926280371077174) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 138001461477438) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 999900284157935664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 15436144668)) (node (node (lf 48930482233353) (lf 1117015865775882304) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144030826654) (lf 792708307113869320) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906676941) (lf 16644636811)) (node (node (lf 123705863905425) (lf 1130493675550572552) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503843527) (lf 6125039689778361270292) (lf 15503843527) (lf 15503843527)) (lf 69826438225983) (lf 1026943870544117784))) (node (node (node (lf 319495) (lf 16644030492) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 138001058627616) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 8191210140623480274976) (lf 14295916739) (lf 14295916739)) (lf 3211591)) (node (node (lf 5436219409) (lf 1053968768856571958) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 1130534361507938372) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709957996704) (lf 882809986475393086) (lf 123709957996704) (lf 123709957996704)) (lf 94567329153068)) (node (node (lf 85232590831888008332066826) (lf 16644866248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 828743704692031500) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449747505) (lf 1053962168901124186)) (node (node (lf 12013854883) (lf 1130493675819008012) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 909808494495481876) (lf 58829979639883) (lf 58829979639883)) (lf 3449251) (lf 123151745187868)))) (node (node (node (node (lf 155659) (lf 1053944574500093980) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 1130500273425743892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 12348751894) (lf 42336231399437) (lf 42336231399437)) (lf 3211543)) (node (node (lf 1269899) (lf 1117004869317263404) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1130500274633703462) (lf 7449468967) (lf 7449468967)) (node (lf 16510599366) (lf 8191210142822503530532) (lf 16510599366) (lf 16510599366)) (lf 3219847)) (node (node (lf 945853788618653843) (lf 8265096210403906191418) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1414164371814629402) (lf 6051198663690790535176) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1099008066820014244) (lf 100064887291958)) (node (node (lf 4228128799) (lf 8634085149367948017748) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853827) (lf 7010501415318493364236) (lf 117111478853827) (lf 117111478853827)) (lf 2007269) (lf 16644104318))) (node (node (node (lf 1204363) (lf 954875276826345500) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 138000520839190) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 7010510430214329516058) (lf 7449747535) (lf 7449747535)) (lf 3309863)) (node (node (lf 647199) (lf 136354072313908) (lf 647199) (lf 647199)) (node (lf 401453) (lf 138000118513706) (lf 401453) (lf 401453)) (node (lf 745549) (lf 7231916403891613597738) (lf 745549) (lf 745549)) (lf 1053925882802143243)) (node (node (lf 10256632912558071889926) (lf 136351925125178) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216705583) (lf 828752500516749320) (lf 69823216705583) (lf 69823216705583)) (lf 131407411962059) (lf 102263910547514)) (node (node (lf 35736342732825) (lf 1053965466563592288) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 738671705165316116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056379) (lf 7084387477402337886232))) (node (node (node (lf 9463472261) (lf 136354072313884) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1130507970409906202) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 6125057710773940551712) (lf 16040845519) (lf 16040845519)) (lf 3277119)) (node (node (lf 1695919) (lf 136352865108022) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 138003608961118) (lf 12550824099) (lf 12550824099)) (node (lf 15101321375) (lf 8781505959779352690736) (lf 15101321375) (lf 15101321375)) (lf 16644104220)) (node (node (lf 101715631349897) (lf 136352327778368) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 8781505937789120135176) (lf 175926223028272) (lf 175926223028272)) (lf 8523735147) (lf 126457528025099)) (node (node (lf 1008911880453079192) (lf 138001058430984) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912455614601) (lf 720657310145576980) (lf 114912455614601) (lf 114912455614601)) (lf 17249018081) (lf 1053925884144992280))) (node (node (node (lf 1630343) (lf 8043600165833586163756) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1130514567882424352) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 1071944679627096096) (lf 1728659) (lf 1728659)) (lf 3342663)) (node (node (lf 14026940557) (lf 900825491073138746) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287311026) (lf 1130534361642156102) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15504023779) (lf 999903577189843006) (lf 15504023779) (lf 15504023779)) (lf 15436144692)) (node (node (lf 837756402512576650) (lf 8265096220299510841420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9445602263833815416992) (lf 7453151215494289850380) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2056437) (lf 119856096591962)) (node (node (lf 8338730055520019054755) (lf 138001058463756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 1071938082557329428) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3260681) (lf 8456142876)))) (node (node (node (node (lf 548883) (lf 954868679756480540) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 1130511268542185492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 1071964470836232214) (lf 114912724082829) (lf 114912724082829)) (lf 3326231)) (node (node (lf 24740152582149) (lf 1035951071141036076) (lf 24740152582149) (lf 24740152582149)) (node (lf 12819243183) (lf 1130514568285077542) (lf 12819243183) (lf 12819243183)) (node (lf 6376087579) (lf 7453250308979743342630) (lf 6376087579) (lf 6376087579)) (lf 3408255)) (node (node (lf 46732801155093) (lf 8634058113476532584506) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 792708304429301768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 135805726941383) (lf 954865384912748602)) (node (node (lf 6375596059) (lf 136354878619732) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 7010528436916257636364) (lf 125908377182403) (lf 125908377182403)) (lf 16712130791) (lf 125354526343192))) (node (node (node (lf 1597587) (lf 1053954470104891420) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 138001997414422) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 8191102050933888303130) (lf 6375989319) (lf 6375989319)) (lf 3309867)) (node (node (lf 1187975) (lf 8043618185729653817398) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 1130507971886301232) (lf 106114751766673) (lf 106114751766673)) (node (lf 794653) (lf 1071957877793341482) (lf 794653) (lf 794653)) (lf 100064618266652)) (node (node (lf 18143619768341) (lf 1117009268706017344) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251522628260181950494) (lf 6494001586253917896712) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9224444023324234498250) (lf 126456723234880)) (node (node (lf 35736342700049) (lf 16644882558) (lf 35736342700049) (lf 35736342700049)) (node (lf 179225160597510) (lf 855765297221779476) (lf 179225160597510) (lf 179225160597510)) (lf 2105589) (lf 7822284261949826400280))) (node (node (node (lf 10000375941) (lf 1053965465221333020) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1130517866014703642) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 765699903489130528) (lf 123709085573325) (lf 123709085573325)) (lf 3408193)) (node (node (lf 2214731789) (lf 8634031089679745056822) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856916) (lf 1130514569895690302) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510338081) (lf 936845485422542896) (lf 6510338081) (lf 6510338081)) (lf 837764098019508268)) (node (node (lf 101165808427144) (lf 112163608838220) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115691389105) (lf 999873890375893000) (lf 106115691389105) (lf 106115691389105)) (lf 131407411994799) (lf 981901276328181844)) (node (node (lf 2617548835) (lf 137997836812296) (lf 2617548835) (lf 2617548835)) (node (lf 110514207752328) (lf 747678907909849108) (lf 110514207752328) (lf 110514207752328)) (lf 3195139) (lf 981879282806915100))) (node (node (node (lf 110511187370117) (lf 7527109346167288709164) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 1130534359092019232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 828755800930730020) (lf 48933972254741) (lf 48933972254741)) (lf 3178833)) (node (node (lf 11879587985) (lf 1026926280639512634) (lf 11879587985) (lf 11879587985)) (node (lf 106115288719513) (lf 1130534361910591562) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772475619) (lf 1071965570348023878) (lf 15772475619) (lf 15772475619)) (lf 837769595577647158)) (node (node (lf 8043618172539877081226) (lf 1026940575498846284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 8781316788803793485836) (lf 5033746499) (lf 5033746499)) (lf 2056439) (lf 136354475368544)) (node (node (lf 125905692565637) (lf 1130517865075179532) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 999883785980035094) (lf 129206375243971) (lf 129206375243971)) (lf 3244301) (lf 981884780365135900)))) (node (node (node (node (lf 1138821) (lf 1053947873035026460) (lf 1138821) (lf 1138821)) (node (lf 3288653833) (lf 137998642118676) (lf 3288653833) (lf 3288653833)) (node (lf 936861435992506508) (lf 6272613645666841002010) (lf 936861435992506508) (lf 936861435992506508)) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 1053944574500094004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1130534359494672422) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 7010555472807673069606) (lf 122610245001371) (lf 122610245001371)) (lf 83572212072472)) (node (node (lf 117108257235077) (lf 1117015865373229114) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559227) (lf 693629115311538184) (lf 12953559227) (lf 12953559227)) (lf 1108016365720846534) (lf 1008908580441292858)) (node (node (lf 10805829787) (lf 1117015867520712794) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853765) (lf 1071957875780075532) (lf 117111478853765) (lf 117111478853765)) (lf 16577781943) (lf 8043555118842196099096))) (node (node (node (lf 872488965) (lf 125358553333788) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 138003608223766) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 101165405241370) (lf 14027448519) (lf 14027448519)) (lf 3424565)) (node (node (lf 1302667) (lf 8633913996089433210934) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 1130517867491098672) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 909820589123387434) (lf 1826911) (lf 1826911)) (lf 116557292929052)) (node (node (lf 48930482233367) (lf 1117012567240949824) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084410014100092207262) (lf 765686709349597192) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9224444022773874507946) (lf 105562445430848)) (node (node (lf 87046201075363972919820304) (lf 1130484879457419272) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893181639) (lf 6272586620770541846548) (lf 13893181639) (lf 13893181639)) (lf 2007229) (lf 8633995044390051610648))) (node (node (node (lf 13221666949) (lf 128658296356892) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 1130493677161185312) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322190992) (lf 8781442900588476366880) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178821)) (node (node (lf 3288473609) (lf 981884782781349942) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1130534361105285182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288929) (lf 104465953390654) (lf 6510288929) (lf 6510288929)) (lf 125355869429804)) (node (node (lf 50031738724379) (lf 125358956937306) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171377) (lf 6051198665889813790732) (lf 106115557171377) (lf 106115557171377)) (lf 131407076245678) (lf 116557293273172)) (node (node (lf 11476967587) (lf 1130484879725854732) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 855765298966937620) (lf 58829174317131) (lf 58829174317131)) (lf 3260675) (lf 136350984929308))) (node (node (node (lf 900803497552822404) (lf 837764097147093036) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719403) (lf 138001058660388) (lf 3288719403) (lf 3288719403)) (node (lf 1098995421161226388) (lf 828759099465662500) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244383)) (node (node (lf 1543675923) (lf 981894682412531770) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897432) (lf 138003608223832) (lf 105565532897432) (lf 105565532897432)) (node (lf 15772442787) (lf 1071967769371279434) (lf 15772442787) (lf 15772442787)) (lf 954863185621057590)) (node (node (lf 15944730714125) (lf 136354744336460) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 828747003226963980) (lf 15235326147) (lf 15235326147)) (lf 2056419) (lf 16644866187)) (node (node (lf 125355399856260) (lf 1130488178797658132) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 792723697592205334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162383) (lf 136351656099868))))) (node (node (node (node (node (lf 155653) (lf 954865381221548060) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 1130494775867523092) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 936845484885409814) (lf 44535388921925) (lf 44535388921925)) (lf 3326223)) (node (node (lf 352267) (lf 8043699245025388494892) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1130525563267301412) (lf 4228243499) (lf 4228243499)) (node (lf 14899888326) (lf 7674638258362913259556) (lf 14899888326) (lf 14899888326)) (lf 3252619)) (node (node (lf 14161191059) (lf 1035940076964118586) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 630578720528236552) (lf 1531963) (lf 1531963)) (lf 1099008066820260004) (lf 1053942377691824182)) (node (node (lf 1302559) (lf 981901275455766612) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 720652912099065868) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1728691) (lf 15436070923))) (node (node (node (lf 1204359) (lf 123158724870172) (lf 1204359) (lf 1204359)) (node (lf 303113) (lf 137999715434518) (lf 303113) (lf 303113)) (node (lf 5436465227) (lf 828752501724708890) (lf 5436465227) (lf 5436465227)) (lf 3277089)) (node (node (lf 253969) (lf 981901273039798324) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1130512369530224682) (lf 1450033) (lf 1450033)) (node (lf 9224371956382669815962) (lf 999890383050309670) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 954846693215076376)) (node (node (lf 116558434312324) (lf 126456320475194) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956091) (lf 720650713075810312) (lf 69823350956091) (lf 69823350956091)) (lf 9076870067985174806694) (lf 1053944576446644282)) (node (node (lf 14966841503) (lf 126458467958874) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1071933684510818316) (lf 125908377182341) (lf 125908377182341)) (lf 140754200461496) (lf 7084369463003828371480))) (node (node (node (lf 2483134469) (lf 1008926169741606940) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 1130496975293464602) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 936833390794637338) (lf 16040714443) (lf 16040714443)) (lf 3440955)) (node (node (lf 1695879) (lf 8633941017687197483062) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 138001998348358) (lf 12550856883) (lf 12550856883)) (node (lf 12913288357382577569822) (lf 1071957878195994672) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 15435268107)) (node (node (lf 88520954912905) (lf 125357211500608) (lf 88520954912905) (lf 88520954912905)) (node (lf 860289795624386718) (lf 8781442887394336833544) (lf 860289795624386718) (lf 860289795624386718)) (lf 15906676909) (lf 13422878846)) (node (node (lf 123708011454617) (lf 1130494775062216712) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 6272613642368306118676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1720444884563640382) (lf 8634085116382599184408))) (node (node (node (lf 581639) (lf 136350984994860) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1130507970812559392) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 891800693055733792) (lf 14295916691) (lf 14295916691)) (lf 3227975)) (node (node (lf 9731940489) (lf 126456052039734) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 1130514570432561222) (lf 105015642841255) (lf 105015642841255)) (node (lf 140752589668512) (lf 909831584239665214) (lf 140752589668512) (lf 140752589668512)) (lf 116557292929076)) (node (node (lf 85232590957989897477251082) (lf 128658297127018) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933595545760) (lf 7010429357724455305228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 663601) (lf 136354072715354)) (node (node (lf 15235080355) (lf 1130494775330652172) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 936830092259754004) (lf 58829979607107) (lf 58829979607107)) (lf 3383707) (lf 15301247004)))) (node (node (node (node (lf 286731) (lf 136351924568092) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 138001058529300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996941) (lf 104459510726678) (lf 5167996941) (lf 5167996941)) (lf 3227927)) (node (node (lf 1400971) (lf 8265096202707324796972) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 138001058676774) (lf 7449600047) (lf 7449600047)) (node (lf 135254830104774) (lf 909817290588504100) (lf 135254830104774) (lf 135254830104774)) (lf 3416479)) (node (node (lf 1220629) (lf 8634031091878768312378) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 828743704423596040) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407143526599) (lf 864793387331960839)) (node (node (lf 6375612447) (lf 1117015867118059604) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 738667310608580620) (lf 125907571876035) (lf 125907571876035)) (lf 2007253) (lf 16644137086))) (node (node (node (lf 1335435) (lf 981896874993221660) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 16845832214) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 7305658335394219212826) (lf 5302214727) (lf 5302214727)) (lf 3195179)) (node (node (lf 647215) (lf 136354475016244) (lf 647215) (lf 647215)) (node (lf 4362477613) (lf 1130525563669954602) (lf 4362477613) (lf 4362477613)) (node (lf 745501) (lf 7674638261661448142890) (lf 745501) (lf 745501)) (lf 136349643497496)) (node (node (lf 10256632915856673923078) (lf 8265060184905422045248) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96111964126363120197550110) (lf 7010501413119470108680) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 131407411962027) (lf 918839886428602432)) (node (node (lf 53328528777241) (lf 136354475262048) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 765693303332192276) (lf 1630279) (lf 1630279)) (lf 2105595) (lf 7822257240352062128152))) (node (node (node (lf 10000343173) (lf 119855223881756) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1130511268944838682) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 7010501426313609642016) (lf 1712209) (lf 1712209)) (lf 3309887)) (node (node (lf 7600842271574581133446) (lf 8043699250522946633782) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 138004682702958) (lf 12550824083) (lf 12550824083)) (node (lf 14967070879) (lf 882802289893998640) (lf 14967070879) (lf 14967070879)) (lf 16644136988)) (node (node (lf 87971199090824) (lf 1008918480139583564) (lf 87971199090824) (lf 87971199090824)) (node (lf 175926223028256) (lf 882780299661443080) (lf 175926223028256) (lf 175926223028256)) (lf 7449960527) (lf 126457528541260)) (node (node (lf 1008911880453079184) (lf 1130507969201946632) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455598217) (lf 6125057704176870785044) (lf 114912455598217) (lf 114912455598217)) (lf 17249018049) (lf 837764092583575580))) (node (node (node (lf 1122313) (lf 819749698637578284) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1130517866417356832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 6494001601647080685604) (lf 14698569923) (lf 14698569923)) (lf 3195211)) (node (node (lf 10805715081) (lf 7527136375461634375738) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685277862) (lf 1130517869235929162) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15772459235) (lf 1071961172301512766) (lf 15772459235) (lf 15772459235)) (lf 16644104244)) (node (node (lf 981871590588432522) (lf 1117009269511323724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 7674512144379207122956) (lf 1597507) (lf 1597507)) (lf 2007267) (lf 126458870718560)) (node (node (lf 1351717) (lf 1130507969470382092) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 738675003700232214) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3326217) (lf 837769590141796380)))) (node (node (node (node (lf 548899) (lf 981890277923356700) (lf 548899) (lf 548899)) (node (lf 3288653861) (lf 1130512368053829652) (lf 3288653861) (lf 3288653861)) (node (lf 112713566560397) (lf 111056580591638) (lf 112713566560397) (lf 112713566560397)) (lf 3162395)) (node (node (lf 42334217805837) (lf 1117021361991925804) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 1130517866820010022) (lf 16040468655) (lf 16040468655)) (node (lf 6107521051) (lf 765703202024013862) (lf 6107521051) (lf 6107521051)) (lf 3441023)) (node (node (lf 46732801187861) (lf 1117012566838296634) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 101164196741128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 135805726941351) (lf 981886982408585274)) (node (node (lf 4228112407) (lf 1053958869493825620) (lf 4228112407) (lf 4228112407)) (node (lf 117111747322053) (lf 765688908372852748) (lf 117111747322053) (lf 117111747322053)) (lf 2040055) (lf 1053925882802176024))) (node (node (node (lf 1597603) (lf 136353132675100) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 138002265882646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 828755800259641370) (lf 7449731143) (lf 7449731143)) (lf 3440941)) (node (node (lf 1302673) (lf 8264979114614571089974) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1130511270421233712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 696397) (lf 7453340383171314171946) (lf 696397) (lf 696397)) (lf 100064886702108)) (node (node (lf 13745439023113) (lf 954868682575216704) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 828753600028393480) (lf 106115691405495) (lf 106115691405495)) (lf 9224444023324234498218) (lf 1053947875249963072)) (node (node (lf 53330676293657) (lf 136355146350698) (lf 53330676293657) (lf 53330676293657)) (node (lf 179225630400518) (lf 81369766215700) (lf 179225630400518) (lf 179225630400518)) (lf 2105581) (lf 1026926278357811224))) (node (node (node (lf 11074117765) (lf 136354475016220) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 137999044771866) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556937) (lf 828759099197227040) (lf 123709085556937) (lf 123709085556937)) (lf 3440961)) (node (node (lf 3288473613) (lf 1035947773277192246) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1130517868430622782) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 999895880608448560) (lf 53332690018385) (lf 53332690018385)) (lf 864785695783780396)) (node (node (lf 1269787) (lf 125358554284116) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 666609712141336588) (lf 106115691389089) (lf 106115691389089)) (lf 131407344877774) (lf 1008922874092453972)) (node (node (lf 2885984291) (lf 1130525561388253192) (lf 2885984291) (lf 2885984291)) (node (lf 114362699776136) (lf 765693306419363860) (lf 114362699776136) (lf 114362699776136)) (lf 3219847) (lf 1008900880973791260))) (node (node (node (lf 684626317392527492) (lf 8043618180232095678508) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709974640019669132) (lf 1130494776941264932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 7231889378995314442276) (lf 117112149942421) (lf 117112149942421)) (lf 3244369)) (node (node (lf 14027071633) (lf 8633941019886220738618) (lf 14027071633) (lf 14027071633)) (node (lf 136902151184567) (lf 138002668650576) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 936859779073704010) (lf 15504007363) (lf 15504007363)) (lf 864791193341919286)) (node (node (lf 18143888236565) (lf 1117012568046256204) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 76971719704588) (lf 13356277955) (lf 13356277955)) (lf 2023651) (lf 15436906635)) (node (node (lf 94569074278532) (lf 1130525561656688652) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 101165807435798) (lf 129207314784459) (lf 129207314784459)) (lf 3260685) (lf 1008906378532012060)))) (node (node (node (node (lf 1204357) (lf 136352327270428) (lf 1204357) (lf 1204357)) (node (lf 401447) (lf 1130525562193559572) (lf 401447) (lf 401447)) (node (lf 1062963875027697804) (lf 7010483408616565243930) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3293467)) (node (node (lf 774698310208405636) (lf 954868679756480564) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 1130500274902138922) (lf 12819226791) (lf 12819226791)) (node (lf 1126021967331868874) (lf 792724799788285990) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 83571943833624)) (node (node (lf 83572884127876) (lf 1008908579568877626) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 6051252706886319079432) (lf 12685107373) (lf 12685107373)) (lf 1108016365720846502) (lf 125356808290311)) (node (node (lf 12819112095) (lf 1008926171754922074) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 855760900920426508) (lf 125907571875973) (lf 125907571875973)) (lf 2023607) (lf 837753097467363352))) (node (node (node (lf 1409359877) (lf 126458064961564) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 138004682096662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 855768597501820954) (lf 14966989007) (lf 14966989007)) (lf 3359031)) (node (node (lf 1433739) (lf 1116994974383554614) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 138000521166896) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825498701915) (lf 999892582073565226) (lf 69825498701915) (lf 69825498701915)) (lf 116557561364508)) (node (node (lf 48929945346057) (lf 981890280339488832) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299327662) (lf 828759097586614280) (lf 864796144299327662) (lf 864796144299327662)) (lf 15906726117) (lf 112163608944716)) (node (node (lf 87046201075363972919787536) (lf 137997836271624) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007486189767) (lf 7010456383720266088468) (lf 127007486189767) (lf 127007486189767)) (lf 1941693) (lf 8634031073187070640152))) (node (node (node (lf 13221798021) (lf 16644882460) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1130494776672829472) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 101165807894560) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195205)) (node (node (lf 5435957257) (lf 1117015865104793654) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091763) (lf 1130512371275055172) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287299617) (lf 1071961177267748926) (lf 53332287299617) (lf 53332287299617)) (lf 126455381057580)) (node (node (lf 50031738740763) (lf 136354073215066) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288670369) (lf 6124985642184786214924) (lf 106115288670369) (lf 106115288670369)) (lf 1076488969238724782) (lf 1008926172627337306)) (node (node (lf 12013838499) (lf 137998104707084) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 882786896731209748) (lf 50032947060803) (lf 50032947060803)) (lf 3293443) (lf 94566456066076))) (node (node (node (lf 900803498022609030) (lf 1116998272247398444) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719399) (lf 1130507971080994852) (lf 3288719399) (lf 3288719399)) (node (lf 134154714382484) (lf 7010555471708161441828) (lf 134154714382484) (lf 134154714382484)) (lf 3277151)) (node (node (lf 1812111379) (lf 126457260490810) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 138004682096728) (lf 136352328261814) (lf 136352328261814)) (node (lf 8634112179769926238370) (lf 1071971067906162768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 954863185889493046)) (node (node (lf 1946378253) (lf 136354878554188) (lf 1946378253) (lf 1946378253)) (node (lf 13624729795) (lf 7010456379322219577356) (lf 13624729795) (lf 13624729795)) (lf 2056403) (lf 15301959806)) (node (node (lf 125355869642884) (lf 1130491477332590612) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478226456714) (lf 90165859352598) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3211535) (lf 100064014286876))))) (node (node (node (node (node (lf 286725) (lf 981886979388424220) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 1103475377126588436) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448843) (lf 96762929217558) (lf 5436448843) (lf 5436448843)) (lf 3195157)) (node (node (lf 614411) (lf 1026932876769853484) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1130534359360454692) (lf 7449468971) (lf 7449468971)) (node (lf 16510599378) (lf 792723700276658212) (lf 16510599378) (lf 16510599378)) (lf 3449251)) (node (node (lf 12013756563) (lf 8633995063081749282874) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 5682263782215928414216) (lf 34638576050203) (lf 34638576050203)) (lf 1099004218327990436) (lf 136351656763446)) (node (node (lf 2214846491) (lf 1026943874570649684) (lf 2214846491) (lf 2214846491)) (node (lf 1459208065340948484) (lf 6493992581253686394892) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9224480056518695862450) (lf 136355146457194))) (node (node (node (lf 1335431) (lf 15302459420) (lf 1335431) (lf 1335431)) (node (lf 401417) (lf 137999849668630) (lf 401417) (lf 401417)) (node (lf 5436465223) (lf 738675007189975066) (lf 5436465223) (lf 5436465223)) (lf 3227943)) (node (node (lf 385041) (lf 1008922871206674484) (lf 385041) (lf 385041)) (node (lf 4362477615) (lf 1130514568553513002) (lf 4362477615) (lf 4362477615)) (node (lf 794715) (lf 828759099868315690) (lf 794715) (lf 794715)) (lf 981868290979348504)) (node (node (lf 84022336846697872777953286) (lf 1117021362931449914) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956087) (lf 6125057697579801018376) (lf 69823350956087) (lf 69823350956087)) (lf 61030076604459) (lf 1053944576715079738)) (node (node (lf 999903581619609754) (lf 136354072608858) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7822338331541218279556) (lf 693635708220522516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056427) (lf 8633895965198249279512))) (node (node (node (lf 4630683653) (lf 125358956036124) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1130500273828397082) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 999883785980543002) (lf 14966972615) (lf 14966972615)) (lf 3211583)) (node (node (lf 1433759) (lf 1116998272918487094) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 138002266783818) (lf 12282388643) (lf 12282388643)) (node (lf 15101321435) (lf 855780692129726512) (lf 15101321435) (lf 15101321435)) (lf 15436177436)) (node (node (lf 101715631349909) (lf 136354878455872) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 101164197281800) (lf 1581121) (lf 1581121)) (lf 15906480301) (lf 954875280517398604)) (node (node (lf 864779649745617040) (lf 1130496974085505032) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912455614661) (lf 6493974571253223391252) (lf 114912455614661) (lf 114912455614661)) (lf 1720444884563509310) (lf 1117015863091527704))) (node (node (node (lf 1122439) (lf 6863008545114027376684) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 1130511269347491872) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794259) (lf 909815091565248544) (lf 1794259) (lf 1794259)) (lf 3260743)) (node (node (lf 10805715085) (lf 1117021362663014454) (lf 10805715085) (lf 10805715085)) (node (lf 855785096552530086) (lf 1130517868967493702) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1153045214564843680) (lf 936853182003937342) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 116557561364532)) (node (node (lf 85232590957989897410068490) (lf 15436677246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595480224) (lf 7231790286609372577804) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 974899) (lf 119855223881735)) (node (node (lf 12013887651) (lf 1130496974353940492) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 8781587009179482718228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3178761) (lf 128649974415388)))) (node (node (node (node (lf 548875) (lf 102263037575196) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 1130507970007253012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 999903577189629974) (lf 44535388872717) (lf 44535388872717)) (lf 3277079)) (node (node (lf 1663115) (lf 8634058105779951190060) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1130507971215212582) (lf 11879702699) (lf 11879702699)) (node (lf 1549291054346960920) (lf 999889283538681892) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3359103)) (node (node (lf 29139004497941) (lf 8265123232001670463546) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 7010429355525432049672) (lf 105015911211163) (lf 105015911211163)) (lf 131407143526567) (lf 864793392365174842)) (node (node (lf 2080595991) (lf 1008922873220038740) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 747674509863337996) (lf 117111747289283) (lf 117111747289283)) (lf 2023543) (lf 774702701744455704))) (node (node (node (lf 1597579) (lf 1008918473160097820) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 138001460477974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 7453232287984164061210) (lf 6375989323) (lf 6375989323)) (lf 3244331)) (node (node (lf 81605370723245044590002182) (lf 16644866100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 1130534359763107882) (lf 4362477585) (lf 4362477585)) (node (lf 794709) (lf 792726998811541546) (lf 794709) (lf 794709)) (lf 9060122652)) (node (node (lf 10256632915856606773254) (lf 8265096213702441074752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608856825886) (lf 738665111585325064) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 131407411765419) (lf 981890281211904064)) (node (node (lf 35736342732817) (lf 16644882660) (lf 35736342732817) (lf 35736342732817)) (node (lf 1468216364241534982) (lf 792714901499068436) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 2056429) (lf 8633913979596758794264))) (node (node (node (lf 11074084997) (lf 125359358738460) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1130512368456482842) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 738678305724858400) (lf 6510223437) (lf 6510223437)) (lf 3350935)) (node (node (lf 1187857) (lf 1035940076695683126) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 1130511271360757822) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008928926708908190) (lf 909823887658270768) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 819749699509993516)) (node (node (lf 101165808427156) (lf 125358017413196) (lf 101165808427156) (lf 101165808427156)) (node (lf 175926222913568) (lf 909801897425715208) (lf 175926222913568) (lf 175926222913568)) (lf 8523735119) (lf 136353133158476)) (node (node (lf 1008911880453030032) (lf 1130514566271811592) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114362699792580) (lf 6493992585651732906004) (lf 114362699792580) (lf 114362699792580)) (lf 17248821441) (lf 918828887084204060))) (node (node (node (lf 9739988966106397196292) (lf 7084387488397454164012) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486564) (lf 137999447425056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 828753601907441700) (lf 14698569875) (lf 14698569875)) (lf 3244363)) (node (node (lf 11879456905) (lf 8043645209526441345082) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287311014) (lf 138002265997386) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15369789635) (lf 8781587035567761784900) (lf 15369789635) (lf 15369789635)) (lf 16644137012)) (node (node (lf 981886983952621706) (lf 954875279644983372) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4765294659) (lf 666609716570521612) (lf 4765294659) (lf 4765294659)) (lf 2007251) (lf 1053965467436007520)) (node (node (lf 3557138469) (lf 1130512367516958732) (lf 3557138469) (lf 3557138469)) (node (lf 113813212455107) (lf 855768595756695574) (lf 113813212455107) (lf 113813212455107)) (lf 3178765) (lf 864791188308672540)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 1103492969312894996) (lf 2617548809) (lf 2617548809)) (node (lf 114912724033677) (lf 122052099637270) (lf 114912724033677) (lf 114912724033677)) (lf 3195163)) (node (node (lf 80999653353768227677749252) (lf 1053942375476805684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 137999850078246) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 8191120071929467584550) (lf 52232909840411) (lf 52232909840411)) (lf 3539327)) (node (node (lf 83418980732527781374738436) (lf 981886981804605498) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224218816401005428890) (lf 74772696449032) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 131407143297191) (lf 981886982677020730)) (node (node (lf 6375596055) (lf 136353669955668) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 792710506137124876) (lf 125907840344261) (lf 125907840344261)) (lf 16712130743) (lf 136349642620952))) (node (node (node (lf 7158066364012550996100) (lf 981901273039798300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 138002668584982) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 765696604954247194) (lf 7449862223) (lf 7449862223)) (lf 3375413)) (node (node (lf 1433745) (lf 1026922981836144694) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 1130512369932877872) (lf 105564995961004) (lf 105564995961004)) (node (lf 696349) (lf 855777393594843178) (lf 696349) (lf 696349)) (lf 102263909990428)) (node (node (lf 48929945346069) (lf 8265123235300205346880) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372703) (lf 7453232278088559411208) (lf 106115691372703) (lf 106115691372703)) (lf 9224444023324234301610) (lf 136352327852096)) (node (node (lf 87045020344130017658339344) (lf 1130480481410842632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1468216364241534982) (lf 1071938082556788756) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 2105533) (lf 8633941001194523066392))) (node (node (node (lf 13221601413) (lf 123153758814236) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1130525562596212762) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 7674638256163890004000) (lf 123709085556881) (lf 123709085556881)) (lf 3522881)) (node (node (lf 5435957261) (lf 8634058111277509328950) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 138001460691006) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 1071953475720118320) (lf 53332690018337) (lf 53332690018337)) (lf 109962706640940)) (node (node (lf 32437539397651) (lf 136353670561876) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744825) (lf 5682263784414951669772) (lf 141300197744825) (lf 141300197744825)) (lf 131407344877742) (lf 126458064961547)) (node (node (lf 2886000675) (lf 1130534357481406472) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 792714904183635988) (lf 1663051) (lf 1663051)) (lf 3227907) (lf 125355868651548))) (node (node (node (lf 7379382255801213173892) (lf 8633913990591875072044) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488437388) (lf 1130496975964553252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134154714497220) (lf 7674611236765148987428) (lf 134154714497220) (lf 134154714497220)) (lf 3342673)) (node (node (lf 14027202705) (lf 1116998273186922554) (lf 14027202705) (lf 14027202705)) (node (lf 136901614297241) (lf 1130525566220091472) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504007331) (lf 8781587038866296668234) (lf 15504007331) (lf 15504007331)) (lf 109963377696822)) (node (node (lf 18143888236557) (lf 981896877409255500) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 6125012663782550487052) (lf 13624713411) (lf 13624713411)) (lf 2023635) (lf 128658162409578)) (node (node (lf 125355869642914) (lf 1130534357749841932) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 87966836064278) (lf 129207314800843) (lf 129207314800843)) (lf 3293453) (lf 126456051449884)))) (node (node (node (node (lf 1335429) (lf 105561572507676) (lf 1335429) (lf 1335429)) (node (lf 319497) (lf 1130534358286712852) (lf 319497) (lf 319497)) (node (lf 1062962225558880396) (lf 720660608680460314) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178785)) (node (node (lf 918813498284261508) (lf 981890277923356724) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 138001058709546) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868826) (lf 855775194571587622) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 83572212269080)) (node (node (lf 954846693886673028) (lf 125356808847418) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 6125039683181291503624) (lf 12953559213) (lf 12953559213)) (lf 1071983720075411622) (lf 125356808953914)) (node (node (lf 14966595743) (lf 136354744451162) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 909804096448970764) (lf 125908377247941) (lf 125908377247941)) (lf 140754200477940) (lf 1053925882802372632))) (node (node (node (lf 2483101701) (lf 1053958868151468060) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1130491477735243802) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 8191210137324945391642) (lf 16040730831) (lf 16040730831)) (lf 3424567)) (node (node (lf 1695883) (lf 837769594705231926) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 1130525564072607792) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451407) (lf 1071950177185234986) (lf 69825364451407) (lf 69825364451407)) (lf 119856096296988)) (node (node (lf 18143619751945) (lf 1026943873228472384) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144299327646) (lf 7010555456314998652936) (lf 864796144299327646) (lf 864796144299327646)) (lf 15906726093) (lf 15436677131)) (node (node (lf 106113677910169) (lf 1130488177992351752) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503794375) (lf 693635712381304852) (lf 15503794375) (lf 15503794375)) (lf 1153058959936815292) (lf 1117009266021662744))) (node (node (node (lf 73735) (lf 15436070940) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 1130496975696117792) (lf 103915460059277) (lf 103915460059277)) (node (lf 1745107) (lf 7674701306558673305632) (lf 1745107) (lf 1745107)) (lf 3227973)) (node (node (lf 3288604689) (lf 1053967669344944182) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 1130514570298343492) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025113761) (lf 111063023157322) (lf 123710025113761) (lf 123710025113761)) (lf 1053936880133685292)) (node (node (lf 50031738707987) (lf 125359359590496) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197695665) (lf 6272559594774731063308) (lf 141300197695665) (lf 141300197695665)) (lf 909393) (lf 126458467663883)) (node (node (lf 15235063971) (lf 1130488178260787212) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 891794095985967124) (lf 58829040083011) (lf 58829040083011)) (lf 3318163) (lf 116553870114844))) (node (node (node (lf 1138699) (lf 864785694911365164) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 1130512369127571492) (lf 4228259887) (lf 4228259887)) (node (lf 14967005383) (lf 7231916400593078714404) (lf 14967005383) (lf 14967005383)) (lf 3318163)) (node (node (lf 1812127763) (lf 109963646058554) (lf 1812127763) (lf 1812127763)) (node (lf 1116998273120780440) (lf 1130534363252768862) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 125909316706469) (lf 1071978764487606360) (lf 125909316706469) (lf 125909316706469)) (lf 981884783385329718)) (node (node (lf 18143888187405) (lf 126457528434764) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 693631314334793740) (lf 14161600707) (lf 14161600707)) (lf 2056371) (lf 128658296627306)) (node (node (lf 3691307043) (lf 1103472078591655956) (lf 3691307043) (lf 3691307043)) (node (lf 8634058123378647646346) (lf 93464394285078) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3244303) (lf 864793387331960860))))) (node (node (node (node (node (lf 548869) (lf 1008908577555300380) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 1130496974890811412) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 1071953475719790614) (lf 44535388921869) (lf 44535388921869)) (lf 3162391)) (node (node (lf 1155211) (lf 1035940076024594476) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1130496976098770982) (lf 4228243495) (lf 4228243495)) (node (lf 16510501062) (lf 855774095059959844) (lf 16510501062) (lf 16510501062)) (lf 3187075)) (node (node (lf 14161240211) (lf 8043735281518988918842) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 5903624711100845686792) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9003074083391570215076) (lf 136351656796214)) (node (node (lf 2214846487) (lf 1035951073825390676) (lf 2214846487) (lf 2214846487)) (node (lf 1459212463387459588) (lf 828752500785184780) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2040053) (lf 128652189614186))) (node (node (node (lf 1597575) (lf 16644636700) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 138000118136854) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 6272640667264605274138) (lf 6376005711) (lf 6376005711)) (lf 3260711)) (node (node (lf 647185) (lf 136353669611572) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 1130517867088445482) (lf 4362477613) (lf 4362477613)) (node (lf 745557) (lf 7010555475006696325162) (lf 745557) (lf 745557)) (lf 125354527219736)) (node (node (lf 10256524826167014998022) (lf 1053944575842664506) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216705591) (lf 6493992579054663139336) (lf 69823216705591) (lf 69823216705591)) (lf 130307900334283) (lf 136351925231674)) (node (node (lf 1318945) (lf 136354878718048) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 720657306387398676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056411) (lf 819738703521300504))) (node (node (node (lf 4630814725) (lf 1053962166686400540) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 138001058578458) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1071941381092212762) (lf 16040714439) (lf 16040714439)) (lf 3244351)) (node (node (lf 1695903) (lf 864791192469504054) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 138002669437008) (lf 12282388627) (lf 12282388627)) (node (lf 15101321423) (lf 8191210149419573297200) (lf 15101321423) (lf 15101321423)) (lf 128652189450268)) (node (node (lf 101715094446217) (lf 1053947874377547840) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356162593) (lf 855758701897170952) (lf 35738356162593) (lf 35738356162593)) (lf 1957999) (lf 981896878281670732)) (node (node (lf 1008894837821472912) (lf 1130500272620437512) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514274869385) (lf 7010483405318030360596) (lf 110514274869385) (lf 110514274869385)) (lf 1720444884026638398) (lf 1117021360649748504))) (node (node (node (lf 1368199) (lf 7084369473998944649260) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 1130512368859136032) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 8781587015776552484896) (lf 1728707) (lf 1728707)) (lf 3293511)) (node (node (lf 11879456909) (lf 1053942376819408950) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 1130525565549002822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589553824) (lf 8191291221909447508030) (lf 140752589553824) (lf 140752589553824)) (lf 119856096297012)) (node (node (lf 120409073868947) (lf 16644636798) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933327044768) (lf 7305577262904345001996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023669) (lf 119855828156506)) (node (node (lf 15235113123) (lf 1130500272888872972) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 999880487445659668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227913) (lf 16643424284)))) (node (node (node (node (lf 286739) (lf 109964048203804) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 1103489670777962516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 1071961172301299734) (lf 114912724082885) (lf 114912724082885)) (lf 3293463)) (node (node (lf 1155085) (lf 1117012565898772524) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1130512369261789222) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 7010528451209908797478) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 46731190542357) (lf 1035947773545627706) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 666607517547266056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 127008828350631) (lf 918836587893719098)) (node (node (lf 4228112411) (lf 136354744402004) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 828755799320117260) (lf 125907840311491) (lf 125907840311491)) (lf 8523800631) (lf 837753097467166744))) (node (node (node (lf 1335443) (lf 125358016397340) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 138001863180310) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 747682206444732442) (lf 7449731147) (lf 7449731147)) (lf 3260715)) (node (node (lf 1187979) (lf 128651317035060) (lf 1187979) (lf 1187979)) (node (lf 532529) (lf 138001058758704) (lf 532529) (lf 532529)) (node (lf 794701) (lf 8781442906086034505770) (lf 794701) (lf 794701)) (lf 9328558108)) (node (node (lf 1253401) (lf 1035944475413348416) (lf 1253401) (lf 1253401)) (node (lf 96114251527134608588390430) (lf 6272640657369000624136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 129207851638955) (lf 125357211607104)) (node (node (lf 53330676293661) (lf 136355147202666) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468216364241534982) (lf 101165002047508) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 2056381) (lf 837753102030815256))) (node (node (node (lf 13221568645) (lf 126458870366236) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 1130514567479771162) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632502292496) (lf 747685504979615776) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3375425)) (node (node (lf 1140957193) (lf 8265096208204882935862) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 1130512370872401982) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843297) (lf 8781560002974881234992) (lf 1843297) (lf 1843297)) (lf 837764092583575559)) (node (node (lf 101165338624136) (lf 136353133690956) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691421881) (lf 936823495189987336) (lf 106115691421881) (lf 106115691421881)) (lf 69826438324303) (lf 136353133191244)) (node (node (lf 1335331) (lf 1130517864806744072) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 738671708655091732) (lf 936859236700815496) (lf 936859236700815496)) (lf 3187075) (lf 954857684640038940))) (node (node (node (lf 84122371432581) (lf 900822191598682156) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707655931444491223180) (lf 1130525562998865952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 6494019616045590200356) (lf 1744981) (lf 1744981)) (lf 3293515)) (node (node (lf 14026940553) (lf 8265006138411358617658) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161190) (lf 1130525565817438282) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15369789603) (lf 999906875724726340) (lf 15369789603) (lf 15369789603)) (lf 837769590141796359)) (node (node (lf 981886983751221386) (lf 8265123241897275113548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730115) (lf 8191020978444014092300) (lf 5033730115) (lf 5033730115)) (lf 2007219) (lf 136354475335776)) (node (node (lf 125905692565667) (lf 1130514566540247052) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 84668301131798) (lf 120410282221763) (lf 120410282221763)) (lf 3195149) (lf 954863182198259740)))) (node (node (node (node (lf 1106053) (lf 125357210992668) (lf 1106053) (lf 1106053)) (node (lf 319525) (lf 1130514567077117972) (lf 319525) (lf 319525)) (node (lf 1062963875027697860) (lf 130849266401302) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3244315)) (node (node (lf 81000833945388945089052676) (lf 954865381221548084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1130525563401519142) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066955) (lf 828759099599880230) (lf 122610245066955) (lf 122610245066955)) (lf 83571943637016)) (node (node (lf 117108257235091) (lf 8634085135074296856634) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227823600260169882) (lf 6493947543058389352456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 135805189808295) (lf 1008908577555300359)) (node (node (lf 6375858207) (lf 8634085152666482901082) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 101164465717260) (lf 125908377215173) (lf 125908377215173)) (lf 2023655) (lf 6862963498122637312024))) (node (node (node (lf 1089541) (lf 1008922871206674460) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 16845045782) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 792718202718519322) (lf 14027448523) (lf 14027448523)) (lf 3391797)) (node (node (lf 1695889) (lf 1035930181090885686) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 1130514568956166192) (lf 97318457409680) (lf 97318457409680)) (node (lf 630813) (lf 8781505956480817807402) (lf 630813) (lf 630813)) (lf 105562444922908)) (node (node (lf 18143619768329) (lf 8634058116775067467840) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309471) (lf 8781397851398063046664) (lf 105015911309471) (lf 105015911309471)) (lf 9224435015574619766954) (lf 136352327884864)) (node (node (lf 87046200935750735069642768) (lf 1103463281693196296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490512067) (lf 6125012668180596998164) (lf 13490512067) (lf 13490512067)) (lf 2007277) (lf 864774699795087384))) (node (node (node (lf 11074183301) (lf 16644866076) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 1130534358689366042) (lf 130304007577771) (lf 130304007577771)) (node (lf 941365585509941392) (lf 792721501253402656) (lf 941365585509941392) (lf 941365585509941392)) (lf 3547567)) (node (node (lf 2214731785) (lf 1117012566569861174) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 1130525565012131902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 8781650074967428808752) (lf 53332689952801) (lf 53332689952801)) (lf 981879286095626284)) (node (node (lf 50029725442067) (lf 1008926176720978010) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691323553) (lf 5903624713299868942348) (lf 106115691323553) (lf 106115691323553)) (lf 131407344681134) (lf 136353670062164)) (node (node (lf 11208532131) (lf 1103463281961631756) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 101165002588180) (lf 50033081294923) (lf 50033081294923)) (lf 3252619) (lf 1053936877918584860))) (node (node (node (lf 900799099506311300) (lf 1116994973712465964) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1130500274499485732) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 765702102512386084) (lf 134154714497172) (lf 134154714497172)) (lf 3342681)) (node (node (lf 1204243) (lf 864793391492759610) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 1130534362313244752) (lf 136902151184537) (lf 136902151184537)) (node (lf 15772442819) (lf 999910174259609674) (lf 15772442819) (lf 15772442819)) (lf 918834388870463542)) (node (node (lf 2214830107) (lf 1117015866581188684) (lf 2214830107) (lf 2214830107)) (node (lf 14161584323) (lf 6272586616372495335436) (lf 14161584323) (lf 14161584323)) (lf 2023603) (lf 16644866183)) (node (node (lf 1026915284114751620) (lf 137998641578004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 1071944679626637334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326221) (lf 1053942375476805660)))) (node (node (node (node (lf 1597573) (lf 112163608428572) (lf 1597573) (lf 1597573)) (node (lf 3288637449) (lf 137999044263958) (lf 3288637449) (lf 3288637449)) (node (lf 1062963875027648652) (lf 6125057707475405668378) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3211553)) (node (node (lf 7527046280383705464964) (lf 136352327270452) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 1130507971483648042) (lf 16040583343) (lf 16040583343)) (node (lf 1126021967331803290) (lf 8191210143922015158310) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 837753102903230488)) (node (node (lf 116558434312338) (lf 1053968769125007418) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564735) (lf 6493974564656153624584) (lf 1564735) (lf 1564735)) (lf 1108012517094375590) (lf 126456320581690)) (node (node (lf 12819095707) (lf 1053968771272491098) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 936825694213242892) (lf 117111747289221) (lf 117111747289221)) (lf 1153058410315284664) (lf 136349642817560))) (node (node (node (lf 4630585349) (lf 136353669611548) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 1130493676758532122) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 891797394520850458) (lf 13893198023) (lf 13893198023)) (lf 3359035)) (node (node (lf 1302663) (lf 8043645207327418089526) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 1130534360165761072) (lf 3959857203) (lf 3959857203)) (node (lf 12913153249393756454942) (lf 936849889374634032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 123154631229468)) (node (node (lf 48929945329673) (lf 8634085138372831739968) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299262110) (lf 7674638242969750470664) (lf 864796144299262110) (lf 864796144299262110)) (lf 15906726061) (lf 16644636807)) (node (node (lf 123705863954585) (lf 1130491476527284232) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777987) (lf 6051252713483388846100) (lf 15503777987) (lf 15503777987)) (lf 69826975096895) (lf 8634058094784834912280))) (node (node (node (lf 188423) (lf 128651317035036) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 1130500274231050272) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 855771896036704288) (lf 14698586323) (lf 14698586323)) (lf 3162439)) (node (node (lf 5436088337) (lf 125356540411958) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1130525565414785092) (lf 105015777091751) (lf 105015777091751)) (node (lf 140752589668560) (lf 122058139484248) (lf 140752589668560) (lf 140752589668560)) (lf 136350985707564)) (node (node (lf 85231410240267290920763402) (lf 136354475868256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7121298999747529801888) (lf 6493920523659648335884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 909361) (lf 126458468065370)) (node (node (lf 11476983971) (lf 1130491476795719692) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 7674755343157132083220) (lf 58829979623499) (lf 58829979623499)) (lf 3350935) (lf 119852807651356))) (node (node (node (lf 106507) (lf 918844286689706028) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1130514568150859812) (lf 7449485359) (lf 7449485359)) (node (lf 16577716423) (lf 7305703376888051138596) (lf 16577716423) (lf 16577716423)) (lf 3342687)) (node (node (lf 10403094675) (lf 8043699252721969889338) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 5460866824533992112136) (lf 136351858475160) (lf 136351858475160)) (lf 130307497435301) (lf 981884783653765174)) (node (node (lf 2214830101) (lf 8265123246295321624660) (lf 2214830101) (lf 2214830101)) (node (lf 15235342531) (lf 6272613637970259607564) (lf 15235342531) (lf 15235342531)) (lf 1859795) (lf 16644882567)) (node (node (lf 3691372583) (lf 1130493676355878932) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478159274122) (lf 882802288551657494) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260687) (lf 109963645501468))))))
set_option maxRecDepth 524288 in
private def p30419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c0328073039a051c5388173143935b6033829b03ae35b410445cf8c261b5c1308abf1af227542e782191ada2a626d4c18d0249369e14d82ea8b9f173c53885a91b7a0cea6bcc5cf14e2184c02981cd1595173e30986d704c22afc2d38da901ba372406080c905362a640308de913aa37640978ded05a628ec57d8d79024a181c2e7861d036e133c26a8da69bdb3724060829b153237a44ea8dd9025e018430986d704c22afc06e8da90b520cec1a281b5147618746bc8deb8b9e181c0934de98c261b5c6e4829b153209846c14dd98c26014c6e380729b93069c30986d704c22afc12d8aad00a6371c2d785ab0b520d0c19f836905e237244ea8dbb80ca01ca309c613017236ea309c9f50dae37946ea8a7101a20a4403f85af0b5a184c55682731bb236ec05f81a3033e2bf451d8a5702ea37ac0978137026237a26f5c0fd00be366c6d485a51b7e02b41408a9904120b4c09286070c12173c2e9861d0c2a06dc0b0815f097608ac42f4dbb8dae379414885a91b7537a650e89d500ae35326ecc6d71bca0a442d48dd91b7736ec19f4dd993ea1b5c6f28dd514e200bc6e08a5702ea184c55685af0b5a09cc0eb8a990502018401980d11b5201fc2d385a5018e068c1ff8afd14762bc46cd80fd092a37626f3c6890c29184e4fa86d71bca375453880d11b520a4403f82450b52169c2d2825104862a1401780330086370452b8175012a17b42e786131bce0cfc06381a307fe2bf451d8af101fa12540b04de78dae36ec6f2c5af0b5a16a42d2827104ea022c14b8de09b8f1b5c2d785ad0b52169405780b3016a0cfc1588dc704e2378e13a8de183b2090a6e3c6d70b5202cc05a833f05622afc6c685af0b56039407183691b8e275232fc6870cbd377e21280630322377605685fd0bae376e33183ac9bb3058405686151baf1a242fd4dd5833616a41488dd386ae0cfa36bc6d71595373630e81b69b7f03f402f8dcc9b0316bc2d585a91b01367e6cf8175010e27d26cbc57d0ae2019c1758d968daf16a46df86d7157e0d4419f80b30565370e2d4819b06a60cfa36bcdb9155a1b5c1238a85049227d402980871b86275404d8dc71b19372602e80dd1b5209e40418dc90346067c57e8a3b14ae366c09b8dd181fa373e0568dcd8bfa372e2eb860b024d37262d483431b8f0b7c6e2c2191531370e029808701c6026a6e0c19f1ae536fe36b8db9155a02d405d8291157e091c1248a8513ea36d6029809a9b47051c0394d6b8c1a1a0431348818c0e1a1c2f246058d12181236bcd6b15960d4455f86d7110216a40fa8a8504262a646d182df068535ae36b85a91b460cfa36bcd6b0dad368e440829b05222a6455f821303ea2a1236bc5a70dae16942bd85710166068c0cf819b15fa368c6da4dbd86a62b2a6ddc351159536e62d485a503f7022c0fd4db788220fea6bcc0f701fa35e2699c08d1a6517762ee86289b6b2bc46d9cd4b091536c60a48daf809201ca0fdc297047d07d60fa801d03f536b62d485a71b5702240b64da9830e28ea6d3c4cd15f9369634385f89b47295c5388d9f0b4e368624a87d09b3f05cc0ba8a1d13ea3676028809a9b37169c2d28431085a36665748d4b15e1365e2d480bf01820d0a6cac3431b27068c6c74d919b0a2a126c7c57b1a3136362d48d8b816602d41a14d8980ce361e14d8d8583ae08226c1c219157d01e603280789b0302d40768d7f86d20cfa449c5ad0af215a4026804f0a0d22062d585710ad2224c2ce88809afb013c6874d7b897212126bccd7314ad224e2d685ab0b4e16942bc85710ad214042ce83950716224c44786df11120ff41ef8af09aeb15ec2b48d749aef03ac0394d75872e11d26b9c5a90b4e35c604481709adf15ec2b883c3088a12126b6c2df15950cf62bd8571090d0cee19e80c5067535ae0d1819f15fa124452b4d698b160e4c23a4d5b9ab618fa6b3c58b0b3d35960f081e30b09358e2c3859c8c6f1a2c31b4d618b2a161c2e582f30b3d357e0ed80348bc7178c3274d5d8b1e171231dc1b3069518e6347863a8bc318e41a585e10ca5356e34786349ab30af4168463d8bc218f416c4d579aaa1612342c6850c713556017803109f5354e14b823a847b0a5411e4d518b1211d26a7c01b00620e926a6c06501da01ca68dc37b1a35352e046843f06f60ffa2d1c5c90b45352608d802f03f10c562d4831b0629351e2d483149a8b164c2d04d43863a16f26a0c0b7018e071a69fc0690b2e0f0a69ec06501d6050c03a4d3b8cca34e6340860c9a6f02f4061803483b7076c0ee85848907165c2418069087e0f0a69ac08d0b4a274c699c44107fd34c62c9859c9a5f11240654d2d8ae615fc2424d2b8b96168a694c5910b4107360758065029201ca0e4c1cd0166072243dc87b063623d2693c5870b45349621d845a924f16942d489269a47019407680769a4303c468fc35b0571347614985589a37023421f83f69a3315c42424489891215d42414d178b56139a68ac9cd092a274a689c4850906165c6884d07811a0dd46834d11887201a41e283730785343e03280ef079601da686c19d09ba10ec2664d0b80ca10e41e483c29a13019407783cb00e9341e207843707ed34160ef823a8d1b1a3c3464d03820e05aa231c57f0aea147c28c829d041111862308463006934061608321060d33fe0ef82950421) (q (ReplayFast.packedGroup 6 0x29ca6c9c29f13ff16942ab49b981fe3702447c7970546364c2eb487783ae07ca431c0b3017236723ecc7d910c627640b989dc90c705f40ba89f88fb327ec51e817913bd1e5e3cb89b90fb20c7c2d385a90426223c43b886302b2399a4dcc5a905ee0bd419d47979372398414f8dc30f32006c025804d1b6237043cb821313fe04c4511479784261e5a3ccc0650b4a01cc05b85568f2f16a43cb85a70f3201347368a3e9373398414f8dc31cca39c410c8e4b137e26ec0298057136a26e40be81310f1939c67308d93853e16a46c94e659cc20a7c2d48e651b27364c1a182f1067d39967328dc11cc20a7c6e18219137e26ec4de8e6f02722742737c5a70b521e643cb8e6d82b21e32735c0c70aad39960178e649cd310842ab4e67857e38f2732c1f31c9538c67188a1f030a2882731c12501fa03e44fc4e498c4e08026ebc0ad1bae18aa717ce491c5e2792730c55f0b9d397e07180729cbb15845754e5b8b4e16945528d4b154539662d385a507f638d42008039012d395e0ea82009cab1a0c3124e5381fa381a728ca27140e2714727c1330249393606c80d31369392e109821913813926126824914e936c6026821314b1179e34185e68baf174c7068db10b9e169c51285d7030e065452d8a971a1a391e2b08a929c1b16a42d2807d0102020c5208a87033e38326d8c0cd01ba036452d89c300ca36c22ebc5d3144a38e402f85cf1c8609fc2d480ad0bfa175c3058e4714b60d4c19d82d31c0d391e72381391529391e71c8e4580be049a721c5a70b4a10bc2198e419522352c5474e0780be381a6d8c0d901a6270c6d889e29c7303dc07e8e389c7f03840564e3d859e356c1844e3b8d1e18fa71ccdc1148138de06383429c6b169c2d2808d1a960fec4f6841115c938ce06e80d9137d38c60c3818d147938be12389e09a7b012c69e4e2d8b5215f42b8819b1b860bac1a145ef8d1217ba715c6890c5538a60c28175015a025c713c5f90d0e17b26fec0871bf938962d485a51246152448f4db7886e36da711c42f08662b8a2efc669015a177c3014e218bae387e2fe80ac9c3b15845534e1b8d06198a70cc06100c62a3a70bc1cf048536de04385a70b4a36da1b4c5af0b5616a42be857105d60da419d4e0f86e20ed2706cd73052e382601782429bf316a4169833b06a62aba6f4c5a70b4a10bc21986dd956e352c55a46d79a962b9a2e9c6d71bca36e42e785d30dba2a726d0c60b0249282e2d38429086a2a9c6868aaa8dbb173c36b85d30536019c2d785ab0b52020c6d086dd06d20cec19f82d30166060c0d1819f145629846fc8e0d025e04c4039804b14151b766d085cf0dae174c6f2829b0b52066c1a182d313d228ac0338de9031a03f402f80d304920a1404186dd1c12032c2108e069c1303cc6fac561158d1b762d2808d0dba14945624de99b5a291a6d0c5cf0dae174c5574d7f809601ca446c08d0fa310dc06545d39bca36e414d80670b52169c2d282df1b8636341a182090172031c0c181a3033e007401981cf03ae0ffc6bf85d314be29144f38a7715362af455b8175092a092c3e845d380be37ec6d0888d0ba6091c12489e0911b09fc02f8a7f14d2293c57780dd086a22346e88131142d36862d389e514ea290c52e8aa5155609340ba8da09aff02e46dc8d7f144d1b5e14d80671bd2075c6fa8de90536173c2d785ab0b521b5c70481830346067c0cd836906760b4c7074e159c2202b2705ce0b0159384e341860a9c1f021c3098dfb155e383c029806700e604bc6fcc27f14562984523805f01fa03740928df91c23182c34185fc9c1f37ec5158e0d9392017c13f80d914c2291c6fc813701fa382e2ff8d390249382614d86d71bd2075c029808700ce173c065820b155e019c2bc85710a3210e41dd80771c0b08947024e07815a17f42eb860b025938162b089ce9c0715845284e01831a064451c4dff8a4a28ca6fdc0810106290a6f6c05303e537a66f48dec9be729140c68a289be3021c6ce4def8d0e181a6f6c29b0b520d0c16f8def009237b26f4cdf10b5e16b414d80870c2609b403385cf0166060c0d1819f033637cc04182851bf6082416f8de91bfb012404d4dfb80ce29dc5118a3f14b22a0c06e84351ba204bc098813713fe270402880729ba3017c6e84da59b4a17926fcca2b1592017c21a80ac9bef0a6c0338df585be08226f9c29b00ce082416f8a9c9be316bc2d6829b010e184c136801d1bde02cc04d46198d021862446c21f048e174c5628da31399174e14280830b4e16942178525111a08bc31585d30bf602b406e8a3d092a29ba6f7c5af0b5a0a6c043861304da16a41a182df0dae026a6f6ca791bd32abc10f89c89aff00bc6e080330b4e169406381a307fe28a45118a1f146628e41238525092a223236bc5af0b5616a405980e51afd184e2d485a51bd9173e2d785ad0b52169436b8613010e173c6b6829b1bd209b46f6c1df048537a66b68dc7159537661e283a69b93074c041841508222b84578804706de00526e3c5a906a235e616f833a9adb173c54282171531173e3098dc70dae096c1308053155a2afc04182790b9e02fc0c181a3033e066c57e8a3b14ae29c46cd805f01ba02b46b68d79153136f61a282d3067535e610c89d500e604bc6df45cf8b9e36b452b86130dae098455f80531b8e35b454c821913aa) (ReplayFast.packedGroup 6 0xcd41a4821f11a21e7219ac5a70b4a1efc2d487ad0f9216ac32886550d16195c3208695061215942e284b90976138c3e142f381660ae20e8c06b11c905fe0b685af0b56074452282f3066a28f40bf89bd0432291c52082df14920d9450f81370d1d05fe17981d1148a05fc4fc8065009601cc05a80ef0f3229442b08a56866b0bcc0bf89f9066a26f4032804b1aed0cd60e8822514890bce0bf89f903a22914179822513790bce0a38a4683a305fc4fc816d0b4e15f42b885ab0af60744032804b01da01dc039814702860ba430983351d2a295424383b907923a5a0e8c9bd03a2239c0e8816d0afa15c42d28a1f05d20bc4179835b147a04dc3e347bb81e20ae233ac6750bef19342fb468f8b4a16a445741d183a2184e2b885a90af60a44347833e83a329240e885e31cfd17d6318867d0be9074652985ab0b4a16a407a80f114a228f427384db122e26a4191893e82ff05b43dd8a4705e205fc0a489bd03a239fc1128a4501e2178e14782b883a30b7c6ea879282ff38c40bf8a450216291c0b687bb05e2178c3ec8db5147e039c043812f05a60744524885f051e287c30982b300be398c5218dfb048a183414181d30d021f9242fc16d0f76291c1788e7e83a305fc522810b148e05b43dd82f10bc61f646da8a3f01ce04bc16982df0522290450f82b300c20744731824504aa18345218dfb0d020a043f2c62f045d178e2d285a90fca206442f8809057e0c8c2f1417f947a05b43dd8a4705e216942d4817f0fca206440483471cce292410982df148105fe0bf8a3c9b6b021c07382611b6936960e184e691a316942d487c90f5a1ed444ac3231ccd1eee44a87ba915f1f243d683230f69225608585690b4a15ec23b863e8f7716943ce8a1f026a294a3d2c1df052a090a3c9ca410432291231fc63f021a044441e463f8f76044c3c9416d8f4a34642d2816d0c7e2254193885f13f215a42bd88ae912b1e9468c89f90ad216942bd87f7112a044c23b88d09b47133422284868bb718c400a867d0bb5363613082b69a3334646d64d87851e08224c9c02f02dd22be45784770226264a536c5710af6120251bc0ad1b4a01b23d2ce750f4923964d988e493a31a042ff49b3936628840a089ba936704ec09c89be91cb28dc536813713a11e9631f8e7d1d021e9452382f70b4a23940b6863f0b4a0c9c4d94d7f8b5e16ac0a1814706c51e960b6863f1cfa3a0418f85af0b56287c3d28d7f137a0194025807301da03ac1b24d7f8276294a3d2c5a50f4a0c9c3e44d73816602fc6bf478d89aa294a0b6c78d02da287a4dcc5af0b5616941b284e5052639920b6c78d0b4a16a439289270c7e169c0b680c5018e068451c85c1124b155c51d478d8c7e39f4740831f0f1a16942d48725137216942d482f7124926e62d785a70b5616a45238e8d06c522661478d848f1b16a42d288b90f5a18fc16a87231cfa3a043c68899148e27e452089b906b6380c522829d0f3208244de81d71433087c51f49b9947a04e452948998af635cc3c685a90b4a1eb444c89fb0272286244cc5a90b4a1c942d38e8c8f1b16942d488990f5a15a42bd810b022226e231fc63f0f1a29242d385a90b4a1c940b68d198af634626b9c0ff1ae634660d08d188f1b16a431f85a511321c94391878d1d1616942d485690af627e44048113137311dc485478d8b5e16b44dc8a471c7a29146c38a3f03da084c3c68a4104da0a6c3094d87937238f45228d8d1b0e015c52082191b4626f271ec5a906a20cea46ec2bf03da38f2347c1a3090918fe2d28e91112a169474885690af216b415f83090c7e1a3c31a82cf03d6140c46e4e999b9618b274bc4e709993a4e2eb8a889d233a4474a8d5d0d221a2c3208e6e9d23169474889b29d17169c2d48e8a9d230b042d28e91128e16a4184863f0d1e18d47498ac1148e067c1a1829b052222bc5458aaf04260b3a749c5690b4a15ec17b88af0f920b44085811108ee264a748ce9305823a4274ac5710af635ea749c5a5112a0afc748c3090c7e1a3c32782af06913a3e30080ac9d1b06640b64e8b833e05b2744c2bf05a13a1e15f83089d0b0ffc5684e8384862a7a73ec3450b4a16a44618e7d124d3a062d285a91d01380e52b8a450b4e249c2e08a551a1a380a740c8c311e539fe5208a490afa15c42d285a9143e0bbc16a88c31171239e1a88a46918716944618321064e251a461c5a511ce0c8c46145e386120d242f1863e9cfb0c9445c4e7b857e0b3a73ccad1085e2b6273bc1991b5939d604485a70b5239c2739c0890b4e16a401d8a0d1ce303fc0b74e6f85820c9c1844df181ca37c2736c5a5053e399621e85569b63290c2928a4e8aab0a8c2aa85d30f1a086c5454d81816603ac6c045558f1a15f42b885a9053e36c41a1855505d5345668a89bc8aab0a7c2d285550ae215ec28a848b1cc3169422485569b630a7c3c682a30ae216942bd80c70346066c2ad8dc106d1223e21e80ca8f2f09e413d8a868f1b0a8c3cb85d7053e223c6e18db10f1a398416f8a2514b629043cc89c3026e39ba3ccc04b0f3139863cb82a30bae0a7c2d285a91cd60d0a720c431085a39023c6c29f1b8615c42d4857b0f1a019c16f8343041e068c6e0c51509151e365128a5b1482280c09881730f1936c615185d7053e16a40cf8dc1068600bc00d82df0f32270c0f98d9d843e))) (q (q (ReplayFast.packedGroup 6 0x20c04283359b662a920b7c8e7033206840cf818300ba05bc54f8a5d01ae0cd42b280ac866b239c06380c50ae216942bd828b066a2ab22b2c9250332239c52e81371da105be492819902de159409b8e7482df3a944d48925033e060c06380c5017e02e402e85a70b4a16a40b7802f006203dc1ff81250c1a1a042ff8665015a0a0c142820b15a22b6428a8e0f159d3a960678ea49da70a0c13c8ab09da326a4492818300ba3b442fe4e759cea27ea752c153027a066406380c50b4a035c06d8a6b13be36dc7528a689da31a0c305812a8d53239c4d48925033206840cf818300ba2b5c5378aab01ae020c1418ed1015a17f4341860b0d513b460d080c7018a169c2d28ecf15de352c57384330aae2bf2767c0c7018a1694215842f15ce2bf4763c5150ab526a64d481a105a60f7454b8eab04462a0a6c2c52515dd26a61ee80c50172169c2d285a91b0a264e4d48993150d26a61ee8e41033e2a344d48153027a060c06380c500ba16940418283015a17f434186631d8e2a442928ecd8aae2a62765c05d1d9300fc0364ec787ba390406380b900ba169c2d28d4b07fe3a9c5474e418b4e16947204d85818e03142d28d851d8b10d42ab8d9a9d670a2c5564d8584463612752c5251d6536166c286630d0617f41698199033e060c02e8eab1d8229ec52c80830506035c0564d8585a6031405f8ea504463614761c0c7017201742d385a514fe352c1ff8ea714f93b064738eab14e93afe06380b90b4e16945688d4b07fe3a9c5674ea591ce0b4c0a9813d1d4a14947558eb5844629d2755c0c5017e3612752c2d31d49364616980c5017e3642752c0c5017e0174104820f03ae383c6c682231509363628a822314f9249649282d31b1a3a92754c0c7017201742d385a51a960ffc5188ea786d60eba492c9251d4b08945144925834228e4752819f145a0f7451288e7144e0a0c0cc8a2101ae060c02e8083015a17fc3408649018e03142d28925030602cc06285c1065e39261a282b89b1b0f7451280bf1132088c51143dd82a604f40cc81a1033e060c06280b900ba169c2d48d8d144228b451c80d7050e3a947248ea71d5202b44ed85f90bf600e434386890bda174410a8a23115e289c0ea83dc9c93363410c8a289b1b36347558199018a017410c821514be378472486811d693af621a8d9a9b1b03140598d8d05713aee2d385a911b20c8c4584eb994d2352c5334eb58c1a060c758c05d026e04aa6c6c199042a363475581a10306031c06280b900ba16942d483451d620a1c75a8eb914ea2a0c12181cf0aae39fc54285c1065d3ae60d088af155622bc0c180c7016603142d282b70aae098455689e5086a170403f80ad065e17fc34086489d6f29744578a589b1b02cc06280d7019e29646c689de9d6b0a1c75581990342060c06380c500ba169472486810c1a192419786a914de1704759c55714e11aa60c180b900ba169c2d481370d513ac67558199033e060c05c805d0b4e16a45318a7b026e22bc54f8e490d021834354c6a902493aae0a9813d033206840cf8183018e031405c805d0b4e169475582d514c62b5c10c821503fe035c5588a7b115e2a7c041855715b210d429280ad15a217f46a583ff0d062b3c1b58dda9d5f02cc06282b89d57067c7558ead84323a82755cea913b600e40d08a391d4a067c51682870332288406b818300ba031475380ad0bf61a242e885f90d0e17b40a9813d0172169c2d481fd07bb05bc0cc8a21018e02e42d385a5006203dc07f83ff002a27dc51983dd02fa025a754c2151b6a288a753c08300fe289c12a89da9d4b169c2d2842d086228cc6a58a309327264c1214ea3885a02b2750cab105aa28a2724c28103aa392274fc0fd031a020c18282d502be1f1c74ece130c2d3a6e73e88f29d2318041168e8d8cfa18c26f0c5a50b5229dc54d808b1bc13a2e2d281d51cfe0cac19783050b8227e452b4e7f8c8e1a0c31282009ce339c452b48af83b222ba73bc3ff14fd39c61828aac9cc70ffc55b465d8d061972701c28d150d370632686689af309dc0738255150e0a0c5468d7786a20ae212ac0870b4a16a412a823e94a716942108e43153227e6149855693a3389c05649b980a6096c0ec81f29353035c73b8a5a927f2a6c1828ab0922f16a46bc48e7811605b2468c1751b6a27a2457c5a50b52022c12882408acb04cc2b2485f86a20bba3f2c1d71bed1f26182815e8f8f03f409247c3860a08b23dcc06711311ed6148833e8f4b020c116479993a202b2347c323069104f60bf8e7702791a2e2d785ad0b4a16a413a8273051a090a0b6c5a50b521e9209ec17f00d604f473a814a827b05fc04485a70b5205b4345813d026e39c44fb468b8112169c2d48a21026639c44fd43359b82156a0b6c17f0d1606840cf8183018e0cd41a285a70b4a1f243df879d0d1e05b45168a39097617043e189b9147505b62d4817f0112169c0b686a981ee05ba0b6c0d70b4e16943df86a90b521eb43e4805d02fe02240b682d30ad215ec09286070c1a1a1c340861d0bfe184c0dd84bb02de2b5c01880ff06520ffc50d80ad15de05f431f83d7084627cc23c87b9082a2bd2347c5a70b4a1efc3e48a6314de12ec2e087c3137229c2345cdad02fd190634586408c27017406b8187036a04942e2ce130c41159609e8a20866b16940e8868f0f6a) (ReplayFast.packedGroup 6 0x191c09b80fd0d0636820e8c1fd018e031405f80b90b4e169410f81d104123b04740803303ae149473b41d182de07f44738dfb030601742a580ad0bfe1a0432485f90d0e18740d385a70b4a0b4c197832b0a9205fc49b815903a206d22a6c16f03fa239c6fd818300ba292456c854b1d1602b22a5c5a50a9615344a34e95826e184a745c21f0bfa29ec3418eab145a182c1698e83826e1f1a711ce2315d210ac5784e7f8bf202b2736c347060a21b2731ced304fa2a7a71ec305121938e62d385a5085a10c45688e2d9a962b3a706ce0d05120a2c5464e0d95320a1c56c46d78dae2bba6f0c1d9042a2a0a6bcc2151bc1264e4578215147d24962e084950985175e292891083fb363c0fe8a25043228a46e5816f143e068c5168215144622bc51383050bae0204143819d1442035c0c1805d0b5235e44928993124535e651d85a70af215c42d285a90466247c31585230d12352c2fd8a33085e02b24c9c1fd1b96152451d49258b4e15e42b885a51476148c2928d4b1465175e06280b90b4a16a40e781d50486289a0ffc5a70b4a10bc2198eb883fb07f40ff85d713260b54143816f0306031c02e8219042a249412d8a45147e22bc7458a42924b085410c82d5050e060c02e892514be3adc0ea83051cfe0caa492c219033a3a544928ac906b62af253cca9d115e29e24c9c1ff03fa35e4531821915822ac41ad89929b7f03142ab4db38a4a2a7a6bcc0c503fa07fc71680b3018a08645308d7714bd27a60ce81a314c5264e05980c505722ac2314c6290cfa183c09645d7868a07fc0fe8e950bae249605980c504320ae455e48d183aa0c143c6c2450459175e0ce80b3018a086415c8a5e84b729540ce8a3c83ff07f40b780c50b4e15f42b885a50af6290452d8e2d033a0bbc5468a9703fe096c1eec5a70b523aec1908325122907fe06280c70b4a07fc76642a58b4e16a445f893b064e23b20ffc1fd14b6067454b80c51c5a2a342b8816f1482169c2d285a90af617040ff8a87060a245412dc4951b662a420ffc1fd14b6067454b80c51c5a2a342e0816f1482031c05c85a70b4a16a4121803303b20ffc5398a91092a24ec545835b043e2a220fec2a504b607f40ff83dd05a638f454543dd83fe0a9412d81fd03462a5c7208e391c1a05bc520813701ae060c06380c500ba16943e386130c1a05d434089e30bfe09540568a87050a3b320ffc25b054a07f40d380c7018a169454483690aae175a0fec1a301ae05bc0c180c7017201742d385a507ba23443c686210c461a0c34085d50c1617fc492821903fe07f45228abd010203f40568015085a0dac7314925826e060c02e8003024d1e3646883dd026e035c0c181bb0f1a183434085ff0346035c0b7818300ba08640ff8a45157a020426b80ad157237a47368abe8f1b060c06b81370376068c0b7805d124a1e3452a4925830603f409348d187ba0b4c0d18e3d1592234410a8a7891a305bc5238081026e035c0c180c70172017445788d1153a06d46df82810c4602b43408427085a10c42f98e5915890f760b7821907ba2914523835112490f760c18219026e017407e87c70c2618340ba8681124a189c10a83dd06a227a46da8a7884b70a9409b80d702de060c02e8d7904b608644c98a49156203f43e386130c0e05d434389eb0bca01b46da803d14f5264e12d8d79042a08642be857105de0a940b780c7018a169c2bc85a5132604f45228a3f115e155c52b8db11a96148c73ac54911c5264e0c1813701ae0a1c10a81a7018e031402e85af0b4e16ac2d2808101fa1f1c309860d0c161a0434189250bfe191c1b280ad0656155c18281590aca23562a588d484b735e40b782a5026e060c062805d14822a3407e87c71326184c30589e302e61a0c501864710c6096c54382831bd70c141954d79834e05bc2be857105de0a9409b8183018a01746bc8a41151a020407e899313c637ac0b98a0310c6091412d8a8705060c1473a8db514e6074c74c822c9ceb05bc5208a8d150e0c142d785ab0b520d9474088f71b96152454c4dcb818e03144ff425b84aa096c6e54deb9326278c0b78a41026e060c06280b900ba16942d486a9060a2a1c121825503b2372e6ce8a88932705bc5208081054a04dc06b8183018a02e402e85a50b5205d40da86a90c460c143408a870be608fc122803901291aa607e808113250a962d48345054a0b4c19d86a91af30b546bc8039007a27ac53d8db51d5935e60b78a4901fa04dc06b818300ba01b46f585e494a7031405c85a50b52073c0ea8e829353105404e46a9868a16a415282d306762a3419083250d51264e0af88fd9b96185a354c16f1482069c05980b90b5616a4406817302ea06bc50189e31236014404e84e708a623f2152c345026e035c0b781830166031402e8925148202043e386070c1a1a1c34085ed0bfe264c05682a514e600f410f8a8915160acc6bc82450d52278a152c16f148202041a280d7016603141528a891b6a0acc4f1824500721aa24c9ce41152e068c546834714a62a22492c16f0166031410c892505722912492c183043204dc02e87c70c1a1a043138eaf042a0f72354c1750129159655688af15090f760628de103aa0a04100416f818a02e42d385a50b5206841ee816f13262a5a0b7c1a1018e03142d288e70d521594762816e8acb169c2b885a50af6)) (q (ReplayFast.packedGroup 6 0x60c02e8dcb081e02b42fd86890c56185405980b90cb20e0c3ec89a9060a3afc0b2800f01f608b4508824500aa026a4d4ca5d02e6281a1c1c65902de07f44738dfb1d16060c02e8dcb081e02b42fd86890c2a0e0c182816500223b021c1c38302de07f44738dfb1d16060c02e8dcb081e02b42fc86870ce217940e880b301722a9c52e817513ca36d4028809d14ea100401e844f035601b232cc1fd11ce05bc6fd8dcb081e3a2c0c1805d015a17ec344862b02b207442fe86830bfe1a0432486591352055c3058ea91d8e28844fd8133024d3b1e0b98e4913ed3aa60b781fd11ce37ec0c18ec51c92277c52e8ea914b13b1651389db14463aa6431878d83a61e32724c05d026e049a4d4c17514ba29640e9824b045919660fe88e7081e060c05980c5017e075c724438382de07f44738dfb1d16060c02e8dcb081e02b42ff86810cf617f4341860b0bf21a1c30e83831d723b145568aa51d52297475686a906e217e4343865903a207f447380b3017205cc6da8a0714ea014401e89a9013a2a8420083849d8b372c1c18eb902de07f44738dfb1d16060c02e840f015a17ec344862b060a3b1c11682451d893b1e6e583831d720c140b781fd11ce37ec745818300ba103c05685ff0d0219240e880b3018a02fc0e788e7081e392610482d31c920caa762c1d10166031415b4ec182de07f44738dfb1d16060c02e8dcb081e377275fc05d015a17f4341866306da0eba75dca39143627cc07e817902bd3ae60fe88e702de3ace09e8eaf9b62295a1f5c52507d526a605980b913511aa60b781fd11ce290c0c1805d0d513ab60fe88e714ba05bc521818300ba27940ba86a9944e04dc3e386a9064206d2755c5a70b8212544254ea9830606744928aaa881f0a0c75943839d16372c0b781fd11ce37ec0c180c7017201742d385a507aa0fec1ff840f1b6e10041c18aad05163a14056438386d6007c018803307063a9e25c8ea5875629b2742c5fd0d06198c1b58a2f80ba0eba1c1c16f03fa239c6fd8e8b0306017414180ad0bfa1a0c3318383033a3a121c1c16f03fa239c6fd8e8b0306017414180ad0bf21a1c32c85e50bda28bc53289df007e0e0c04b806d08de1f64097811c945f0a0c745816f03fa239c6fd805d1d4a28bc4ed8a1f007e38a2752c16f03fa239c6fd8e8b0306017414180ad0bfa1a0c30585f90d0e179406280bf026e3a947648a4a9d4b1f1c74cc2d304113a2e6e583ab03fa239c0b7818300ba10cc21884251c46295c55685cf15fa2bdc6db8ad9033a27d41828a71147605d4729c1370d51366e6e38ac8924f371c51541d183fa05bc0c180c7018a01740e88a45124e2ac40cd81a30ba6297c5148abd128e04dc07e8ab50862049c69d83b2924f074406380c50b4a249c6f48557157d1ffe0ba87fe924f07f447381d1153605bc5228305018e03142d385a50b52249c55a8d4b156e251c55f8a198a4a36824a3c5a51d8d004e14183050022004c0b283e30465249e0b781fd11ce37ec0e88a9b0506060c02e80ad0bfa1a0c305816f03a229140fe88e715360c140c1805d0b5e16b419a8a5f145204dc07e81250d520b4c0b981751412279c755826d10c515360198208866b0eac2b8857b065b067424541d1818e03142d2855703a10a9e2ef83b283a307440b781fd11ce37ec0c1805d0ba6398c2a682a703fa239c2e98e6303a205bc6fd818300ba16bc2d585a50b520cd419780ad065a17f451e8a5d06ca1a0c18288f711e6198c2928e8a865f10bc729432d833a07440fe85d311ce398c153833502de37ec0c1805d015a17fc3408649065a170412d8aab060a0cac1698eab043e2a0a196c16f03fa239c6fd85d31cc6060c02e80ad0bfe1a0432482a7065e0b4c1968927043e3b02493c16f03fa0c147558a18866b05bc0fe88e71bf6060c02e8a711ce2067457e8d9b015a17fc34086490656087c6c842a783fa239c2e98e6303a205bc6fd8183018e02e402e85a70b4a251c1538a5714e239c40ce8a3b15fa03f46cd80ad0bf617f434486830c2a198c0b2849515e2352c1ff8ea715d10a9e02e816f03fa07442e988e71cc6251c6fd8183018e02e42d385a5054e0cd42928e53015a17f434186631d16249c5278d4b07fe3a9c5264e8b9ca6031c05c805d0b4e16942e08e85033a29a46a583ff1d4e299a742c0c7017201742d385a515de352c1ff8ea715cd394e2d385a503fe10d47424927860a16a42d3891502de07f44738dfb0306017405685fb0bfa1a2434186150cc6249c71cc0fd0956057a505c24710f1249e7548a32866b37ec0c185a70ae216942bd8a5d1486282c0ce80ad155617fc340867b124a0cd2153cdfb030605fc73e82d3054e29745058e53144d0a9e0c185a70b4a0c1449385c11c720a9c31586890bf602b40ff8e858866067436b4e779a962bba153c2a7046138e62d385a50b5236862498910928f239c6fd81830a9b27a45248ad9153e2b5c71c8a2d015a03f42fd86890c2a19ac2a68525092a058449bc4b707d115360c18e39015a17f434186631d7d152e0fe88e7153e05bc6fd80c7017201742d385a5007a074c00a822f06d6149474241d1855e07f406385a5018a155c2e985ab0b5e069c1b282a911ce398c0b785ad0b5215340e88a57155a39b413681d703fa239c0b78e7114ae060c06280bf00ba0824169832b1476) (ReplayFast.packedGroup 6 0x179430a862b0cd615343c68d4b1bfe03f40b2830514c62b4409b83eb000e01b26ffca2d1466367e00983ea8f1b2b3c182878c9353372c06280c703fa055450881a31b1a239c2a589a8942307f44738a111b96031406381551b1a173c14281d11b0b371c54e4a119b9607f40e881550d5205bc0d28dc70b9e05bc0fe88e71bf6060c02e80ad0bf61a2433581b50b4e16946c28d9f1a96284400880fd07d628ca508ca6102de07f44738dfb0306017405685fd0d06182c5084d9f82aa2b0a6c2c1fd10c7239c54e46038b8236122a6ca7115b2367c182824502ca003c116432f8c0602b20dac15502de07f44738dfb0306031c06280bf017201742d385a5036a066c0ce83351b1a0cb43548305015a17ec2ff86890d0218543248dcb065e352c71c83e794721254519433195fa12541c1432f91ce0cb418285a70b4a2ba457384950b822b8c19883ff05a615320dac15503fa060c06380c50b4e16940da81a307ce36344318d990f92352c4a38e79060a36f447e832e9b7b28ec2178a3291fb017472947c9834605540b781fd11ce37ec0c1805d14ce28c43e480fd026e23f26ccc8e71546251c2a54d8d9b1a0a0c1428acf128e2b626c6c8e7153e2a8c4a3840e90c70f9c0da81a302aa05bc0fe88e71bf6060c06380c500ba169c2d280ad0bf61a2430a862b0f92352c4a3865910c6057c00780fd046637fc51d4863836a0f9c32c85fd0d06182c0d1818302ba0c146de8a628cb317f4341860b0bf21a1c30e81a303fa239c32c8a9e8f9328c45518acf01fa1f221f3c3e71b96218c197c32f14e1218e0fe88e702aa152c055815702b207440b78dfb0306031c059805d02e605d46c68429085e38d45198a1713de36d44318a7f048a074c116862d0d06182c7244d8d82ea02ac0ab81590b4a16a41c18d9f13ea108c1f083d7048a098457b890504622a146e4862d13f71a0c2ea454b9cb610bc55643e7836a068c0fe88e70a960f9c4fbc40f1d810f9e0da81a30a9605640aa81d102de07f44738dfb030602cc05c805d0b4e169405685fb0bfa1a2434186150c5619ac30589a90f1a352c4fb8a7113d229a4009852507ce08c42008093048a02844ef49f782ae05640e8816f03fa239c6fd818302e605d472489f713b636d4762478d94ce05cc0ba8a1313da36d4431878d14f926a60b781fd11ce37ec0c1805d015a17f4341860b0bf21a1c30e81d1153e3ab46da8eb48a9705540e881fd018e03142d2855b128e299c0ba89ed1b6a36320dac15502de07f44738dfb030601742d4832d0d5206944d485cf050a02b42fc85fd0d0e1a0c30e860b0a9627ec51c81b514dd27ee0fe88e702aa0cb40b781a51352173c14286a91bf6060c2d385a5092a36646a58a6913f628ca6ccc15502de07f44738dfb0306299c51889fb826e37422a5c16f03fa239c6fd81550d52060c02e832d034a26a42e78285015a17ec344862b0b4e16940ac89fb0a962b9a4fdc15902de07f44738dfb03a20554354818300ba0cb40d289a90b9e0a1405685fd0d06182c33185fb0d1218ac2d385a5092a36646a58a6902e605d450b89ef1b6a27ec4314d9982ae060c5338e49146126a60e881fd02de06946e38155018e03144a38ac28d53031c06285a70b4a27fc75e8ae71d9e39da2a5ca6f1a9605cc0ba8aef143627cc2928863048a08c21c1c5a70b4a366219ac5a70b4a2b3c56b8d4b092a2b42196ce5b092a2aaa0aac16f03fa239c6fd818300ba372c745815514ae290c4d48285015905561c18dcb03fa239c2d385a50b520cd40aa854b12223a940d18a9f15b20cb42928ad08a970cd40aa8383030601742a586a9034627a47298a2c8d530cd47458dcb02de07f44738dfb030601740d285cf0d5202b41428ebf124f03f451346a98a960cd4354454b866a3a2c6e581570a96068c75f8e8482ab05541c18e8b1b9605bc0fe88e71bf6060c02e8ea9124e02b47618ea4924f0e0c0e8816f03fa239c6fd81830bf61a2430a816101fa249c5164ea982aa0e0c7458dcb02de07f44738dfb030601740ae8ea9015a3afc761c1a31d832a7c1428ad89d7f07f4473816f0306031c05c805d0b4e16940d285cf050a29745138aab092a3924552860d07fe1a041b5866507593aa61c181830bfa1a0c30586a9034627a46dece4914591aa62fe86830c1617e4343861d03a207f40b7818300ba16a40d28dc714c21aa40dac137036a36f43e346a99d16031c05c85a70b4a28e424a86a914650cb60b781fd11ce37ec745818300ba0e0c6e58ad9153e0a1405680c70172169c2d286a882ab0eac2b8857b02aa0cb42a581a31d493a162a581d103fa371c745816f11ce37ec0c1805d015a17f4341860b14c228467248a2a8a970e0c7458dcb03a205bc0fe88e71bf6060c02e8a9f15b2298c142817302ea02b450689eb0bf636d4431868914f609142e8862b0a95130e2e084c293f709140b781fd11ce37ec116823103a62a142928ec2870707f46e5816f11ce37ec745818300ba103c05689a9066a0e0a4d4ce8b1b96031c05c85a70b4a3ae4354ce8507fd0e0e0b781fd11ce37ec745818300ba372c20780ad0bfa1a0c30585f90d0e18741c18659070605bc0fe88e71bf63a2c0c1805d1b96103c05685fb0d1218ac30a81d101660314182815f001e08b412282b68cb31aa452e438382de07f44738dfb1d16)))) (q (q (q (ReplayFast.packedGroup 6 0x110404685a507fe0dac0198d4b063e01742d48efb02da249c1218e0d051a02b42fe86830cc628bc7544efb8b4e110404685a507fe0dac1ea805d1cb628bc33186830bfa02b413b8ecd081d3bde13081551de63bdc77d84331c4610bc2a58069011605b47218219156e0a347724efb9dee0a2c0c7808100ba02b42fe86830c163bec4738efd944e03f4093813b15513bee77b828b0102063c02e80ad0bfa1a0c3058a95092619645194a9580ba289407e812702762a52750c05d1d422aec514813b0255278604089e09df302b42fe86830cc6383a4f0c37100ba37721edc08b01020174056826102aa16942d4828d115e095411f8243048a00940e789e11dca0f6c5714ee58b4e16ac22284cd019603d407884e687b717ec34485d10bf21a1c2f6808100ba29f44f6803d07b52786040805d015a17ec34485d10bf21a1c2f689e1007a085454889e306e23b924f0c5fb0d1217442fc86870bda020402e8a7f13c20dc401c8ee59dca0252773c28b0102063c7734ef784c23bcc18f85a70afa15c42d285a9155a2bc4045816d15323bdc21183e115ee0bbc51d8d0d1cfa03f416a8a711172056474a4ef7955a022c0b68a99063e38340c780810cb228ea2b2caad011605b454c82150ac93bce2d284491de63bd614e85569de7112476186a91d7d3bc62158425154a24945754eed84fa0a1c5444eeb8892063c04086a91dcf2a1c32c8a269d8711244fcc5a513f1196607e82d51c0d098632c84911dce3bac1308ad71b37366c7618eec84c30984040818f1de1098606780db04c13bc62d285a71a962bf45738433050a017405685fd0d06198c57e8ae71ddf10cc6ef4eeb89223b9c555808d02da2a5c7758eed84322af2775c08d051a2842774c5790ae216942d48523123d095614682549dcf12442498aee9b372a5c6cd85d29d8705542d482911d860cfa1edced5012a0f6c772c15700293b8e7498a8a9dc32b3c19f835115853b660aa85a9151a3b6419f4edf85a60d0a6c7c08d0b4e16946c74edd86ea3b6e073841e9b1f10dc07a8d8f07fd3b661a88a8a9daf16942a48e2510b3056442c4ad98b9e2b626c1cd8315313b5601c80989da30d6c5624ecf887229b2491c5790ae216a429189229d93158455b491b95d616ac2d484e514d2135c48d41b58b4a16a40da4e0184322b141a88ab68cb319647008ec91d9b110c4ff4e018cb23b246c886591c023b26149829d1d8f2af4762c219152d38062d28e010aad394e2118e2180ba383a700c65915de2bd405e844715ce388456b8a11155638042d481550686196457783710846017472983ae9d870d445644e5385a62bbc21180db0102017433186650d061a042fe860d015a09e455e8dd514de3a0c1f34e218cb2111c5738371017a108c06d808100ba063c5088aab05063772508c5a50b5205b450846598cb2394c14e829304ee032405d8495032202042d385a51d6a352c6db83ff06d63b04754805d086238846ed4ec181b2033c4f34ddb80ba376a75fca9b1d7308645434eb5853a0a4c74246599ca60a741498277019202ec24a85a70b4a3a146a583ff06d61964756ca9304322ae232cc6591d532a3c745c21915693a1655b82191521394e2d285571c7315c42bd8447091524de2d285a90116090c01289369bdb27bc1388de1849239b249bc5af0b5a16942d4808b047e090c06581d9126d377e02e83b29b9300441d641b5811605b40da4d91887a27fa6c7c0270195299612385549423090c6f08a9693530a7c2ab493781d209d2493c5a90116169414c82430066169c22183fe924b10f4354c5a50532155a32cc08101b6377a2edc5a50b522a94045816d053206d61218a9103b205be10a8a7e82ab169406280c702de055406780db036a27745288db70aae3ae20dac1b5033a363a130c9f31b6e2bd20fec9f51b6e2bda0e8caab13ca2a9c24a8db7154906d60aa80d901ae07f452f81b51b8e29820dac15501ae033c4ef80db14d636dc53481fd11ce29746e58a710a4a169c2d285a914c606d4182836f122229941ed8415120906d60aa80d7019e277c06d8a6b1b6e29a40fe88e714ba372c538852501b2297c052816f1bf6298c1828a2101fa06d452c81d704c237b20dac05d007a074c2ed823282ab07f40b780c7018a169c2d28155036a29346a589471d7106d60aa816f03fa239c6fd8183018e031402e81b503a2066c0ce8d8d0d5202b42fd85ff0d121a0430a862b0cd619ec47e8947124a058432c8926924b16942d388fd1a9624943e48dff01fa05941828ad10a4a24da3e4ca3b0f922b62492ca9f1cb62aac4928aac91fb28c45518acf0f9303f42eac30502c907460da815502de07f44738dfb0306031c062805d0b4e16942d48a11034636346e581d10f92352c2ea86590c2a1a242fd80ad1b7a39e41828915122223f42a78a708cb305840b180fd060a28b22eac0c5018e07f40aa81a31b1a05bc4738dfb030601742a58659015907466e58a11034606d40aa816f03fa239c6fd8183018e01742d385a50b5226a40e8878d1a9636f473c80fd060a245448881650a9e185c53883830d0605d409b842307b2175430589f50f8e2bdc47f8dc91b211e365748a671c4610a40ba8e3483a326a46e580c5018e07f40aa8a11034636340da81d102de239c6fd8183016601742d385a5015a17e42fd86870d12) (ReplayFast.packedGroup 6 0x169c0aa84cd1be6112c2d5828f1dea049c04b8e1d1be63c0456c84291bf336347704df38896169c1308155012e133409385ab1db62b642148f051e060f6c27385610102054c6f98a2901fa37e47034f059c1a3b82781c5a7099a16ac77acdd509cd3b86093808100ba3b7e5168ad501fa063409d8dce9db7025c4fc8d93024e38d276cc0ad0bf217f434386830bca198c036800707593b262d38ad31a1a298a74ac9ff053e38d65468219156138761d5833c9bb7054c7184db78b4e34346ea8ad29b2f169c2d28d85811a0ffa0aecd970195025e0938261088a112456c809703fa05742b08ab482bb055406485a9024e09842228ee1012f049c13084490876025c569815d1572174c10c8a9282bb055406485a9024e098421d809715a60cfc1a88ac6812f049c130844915b2025c0ae85d312071584558415d84c2112404b890282b71a0c3318e20812f049c13084411b0a025c5688dc71589025e0ad812704c2112456c8097050a02dc06480810a4a394c33082b70d120914315823082b7098422080c9024e05542d4815902ba056c5688343067e3754169834514d23a54519415b88420204093826108922b6404b828500ba056c77c4d85824e098404b8441019205542d48d851b6e2b4419f8351158936de13084490ae211142bc8523024e2b642d285a91d153616093826108922b6404b828508821084064808102aa01742d4815b015a17f434186630c4a3b640ea8e5304023b7c568409784c2112409380971b0a239c2e98a9e9b0b098422480971207049c56c8441088a10842bc85710a46240c0ad8e2492070f6c4f08ec887b709fc1448a88879f387454d4097824e025c4738d85153d025e093826108922b6422285790ae2148c04b8e2482af16b40478407083616a44814097824e1084064808102aa16a40ad8159079e025c0ab8255153e0cfc1a88a9c82af049c130844915b2110421089e502ae278a1e7c12704c2112456c844108422a94548815785120f6a04bc03906e2101c04b85f10d06376a093c26102aa169c2be85710b4a16a418f8127019a035c06c80cf01b639646c883051d52021c0ab81fd1dae38d41e78d0d14d2296c4fc82ef144229c447dc2d50a4a22e21e7c1fd063e15f42b885a50b522bac51a8a9305de0b544fc88b90a4a2bda0fec43b088a2b920abc261024e035c06780db1d52021c06c8e591b220c14066815500d6169c2bc85710b4a16a41d581fd1dae27e40ab85231b6e0fec20983cf11f53b5e033828f019507f6130844103f93aa62d389f11a1a277a0abc3ab0b4e15e42b885a50b5227e429181571a1a29a45388e8b8a4a247a0abcaeb15ee14940ab4e598b4e297c6868ab89b23169c5798d0d14ba09544ef4af393e2095455347ff955a09544fa41fd824e036c130843b09262baa0abc3ab1dd1049e13081550b5e169c2d685a50b523aa41138305024e0f546a5844102ae07f43ff8027156a2bb471a8f011e0a023c12483830a9e09c443c4aed8b4a10a477a83828fff169c2d282610882352c54787ff13f23a2a3ffc5a50b4e11046a583d50af215c42d483830a4610a45728d0d0f1a3b5c40641fd82ae098409384411d520c142d28433084a07f477a8723811a169c2d2844102aa13341fd8305044e0c7c2d785ab0b5a16a44fc8ead1b6e3434229827106ca1c8c43782ab11d11c8e2d489e70ffe297a0fec08d0b4e1694130844102aa13341fd85a903fa2bdc68684530ffe29c20abc5a704c205540938441099a133c04685a507fe0dd41b583fb0802352c7548283031e020402e80ad0bf217f434386830bda19c4331860b145e2b6c01f8157152a009c55a844f1c6a092404c4027811a169c2d283ff06ea009c1fd85ad051e363c76d80ca82af049c04685a70b4a098422083ff06ea352c0aa84cd07f610041b58ea9050602040c7805d015a17e434386710bfa1a0c3318a2f15b600fc2fd86890ba217b426781d5002a055c2278e58824f3aa4182818f04c202040aa805d0b4e3c0c21084cd099e36443918ae300d228cc57680fd0276049c303860d0c161a1c34086830c3a18bc30b815f15e6251c578842915d6343453481bb02ea0d1c4f78ab7010e0a3c7724947853a251a579ca3308420a0c18f857d0ae216a454882ef03aa0b5411988bd0a9e086457889f9156d1c8e1308ea91e06169c0aa8421099a133c1828283031e020403585a50b5210bc21183d707c22414391872515e63c0477f8af70c0e183468684550d0e1a0453888e501961874317828f037608c41558abe95e716942d485a702aa1084266831f0afa15c457989f914762a6416a82ef11712bce18f85af0b4e15f42b885ab0b4a16a41778e7d11e60d940e18d0d0f5a28d409d8af29e0b0c7c2d785a70b5616942d48ae5156a343453383651d6b0d1c4794d91875610ac2128e2315d63ad46c84f039d520a0c0c7808100ba02b42fe86830c16124c51980fd024e04ec5764f018b4a3bd277fc05d147603f4093813b15f53bee14789fe8cb3063c04086589def11142248ae89d9b10ec2248af69d53063c13080810b4e16942d48ef7011a352c22083ff00663bec407816d124e090c1468ea90866360a407c08d0b4e16942208155099a0fec1ea831f0b5e16ac72d8433084a2ab45538db71d9a343422989e5052629741b2817515360d1c4074efb8b4e)) (q (ReplayFast.packedGroup 6 0x2844fa417b9c1a05bc04b85a70af215c42d28523155217ec344862b0c2a063c04b808115ee159407a830503aa058c0b2822d0a9a03ec1228a1d02f637c44fa41b582de025c2d385a9036a38344d1836908722bd45498af70b8224541828aa7115e085454049a3831e020402e80ad0bfe1a0433d80970af215c41d585231be6063c040805d015a17f43418625019202f404b85a70b4a16a453e890f13460c1419385c11556385c1004a7d9d9e2bda338c01302c612dc1f241b5831e05bc040805d088610f42238aeb15262b941b882871bb905be338816f036a020402e8a7d13f2383476f4adb8b4e15e42b885a507562b562918aa9934615244cf4a7d812e0204222844908822b3c56c8ad106e2394c718866113db1a24335416f82de19c621084250852108c4fc838282df063c0da844b012e02040aa805d0b4e16ac2d2816f099a27e470680ad0bf617f434486830c2a18ac335860b0ce23bfc54a80691a9619646ff84e71dce03c434fc08b051a032a338c5a702aa27e4040818f00ba02b42fe86830cc6377c2fd86890cd618ac30a85f90d0e19c426684cf0b4a2a3c574844f08021a7c57188d1811a0fea34fc09701021a7c20383eb13da0954551416f831e06d4040805d088a11242208e0d015a17f4341866302de2a3c7108a9082df02040c7805d015a17ec344866b0c56185422484450882025c0b78ae311a21a7c1f2416f8102063c02e80ad0bfa1a0c33185fb0d12185404b816f060a0a9e6e4816482df02040c7805d015a17f434186630aca3b9c4578e5302dd06d61538a11036a29e610e8a8c9423169c2d2842708461b5a0dac18f14220a9c04b808102aa01742d385a913f2383405685ff0d0219ec7548069036a2a5c54c85c1122a1da4260830509ae2a1c52d828d01e2032a0dac081031e017405685a50b4e352c2fd86890cd618542fc86870bca063c04b808100ba16a453c81b5060a24540b2800300da04bc53e83eb1bf129f60aa85f715b62b2a0dac5a50b4e352c2ff86810cf617ec344866b031e025c040856514fa170426084d315520a340da844d07c929e62fd86890c2a17e434385e5031e025c040815500ba001c008806d02ca05840978215060a29e42b28ad515b703c456d4ea98b4e15e42b88ae715d2148c71ec5c1134528461538097010201742d385a5017a03242108a1115ae2b3c0c88d4b088e2b447068ad9015a17e42fd86870d1217b43358e31000e38f454f8e938a4a10141f44e3d8b4a16a412a823f13d6091420380989c630fac1f28a9f080e09544f54df98b822bba53ecaef15560f9412a840713e52846153805d012e29f42108081031e383405683690bfe1a0433d8a111bf12b862fd86890c5618540c78081070615940098ae09bf3063c2108df3952e130c54c4a119be62842570c5fb0d1219ac21080b7017a025c040838307ca1004201840715c227d402a809c942316942d38d4b0bfe1a0433d85fb0d1219ac04b85a91422159418283b911f128460c78421019202f404b80810986284457783eb155537ce2fd86890c2a17e434385e5031e02dc04b808102aa0174003801100da05940b0812f042a0c1453c856515aa2b6e1ad81c495ab112c2d385ab0b4a139475b81ab133615244cb4369812e169c2d48ae7151e2ba42e08915060a0da253ec18f0842032405e80810b4a16a4221844715c62a3c14380ad0bf217ec34386890bda1854315866b11a20f9400380131546095411f89ed048a0262468c287016e02f404084010806101c56d89ed04aa015455188d1013d1a7e0c7808100260da65518215115e29f2153c08100ba10941b489f91c1a1a7c56b8191054d1a7e1b489f91c1a1094040805d031e0a9a334ca8704aa278a2fbc44b0b56139404b85a70b522bf4538856509ae38f21b4c425010201741b48ad7151a06442fb8e0d054d17de2128097010201742218ad106e2394c33086630d121a0c33585fd07ca02b420382810bb727ac12a8a9e86d31094040805d031e0da470680ad0bfa1a0c33184251bbd0da6221818f019202f4212808100ba16942d48261015a0a0c14385db150e0dc412a823f075a278c1228669080e17dc76a426180ba17ec2fe86890d06185433183ad024f063c04b808100220dc40b283050bb5025e0aa85a904c2049c04b80cd01ae036406780db1d92396475482911baa0cfc0438a6b06a210ec0ae409784c20da434f8097053639842e940978d3e0da44738e1d012e049c2d385a5159e2ac46a589471cc639e4770469f86d237cc2d3826102aa025c266812700d616a46db8ad51b8e345c07a88e502a23b5c34f81590d312b5604b8e1d06d20a3c4ff8155004e049c73c8df886d337cc2d3826102a62b542a38ef51e0e0f6c7568d0d1c620da47498f0b043237a2786c61d03753c2e040805d015a17f4341860b043239645148f0981fa3922783cef51e0b05542be85710b523c0e148833f06860d441754ef595aa151c70e81270b4e16945678f051a9639e256ac097024e2b646c98ad49db7364c56c4ad584c2049c04b85a702aa13346f989f91c3a133c040806b0b4a2a345678ad315622b547648d4b0d5234343cb89b3030a2b445168a9f1dc20f8407e81d51c92181c30686870d02187431781b702b208ca6f9c097024e37cc7808ad908523b6c2e98ab104fe3b8276dc09704c2) (ReplayFast.packedGroup 6 0x27fc3098ad9085e009c07a80cb0ed2153c3b046139d7a025c0aa85a70b52130418283690e2a3b922eac22b08420a3c1d5842b004e363c4fc8e22804f009c575422b8842109421484230706251c0138ae282f705ec115818f1bb637546db8328845705ec050828f11ce019c04b808102aa01742d385a50b5238741158dd5067e0d0c1a282d3134627fc2e78613050a02b42fe86830c16175407a8d8f0196021c3b085250d7a29a40ba89ee8c2705545538a5d144e03d409b80fd0196184c043817513c9268e040805d07d2175c14280ad0bfa1a0c30585d5087226ca2eac05d14d63a0c51a422b9c3a05ec050828f11ce019c04b808102aa01740fe89ff1b1a02b42fe86830c1615942ea822b075915965698ad901ea363c2b280ca8457169c2d4822a875b169c5568a9f154e170407a8769019507f60fe83ad07d2175c46a85f7098123565698439159d17de2d385a9060a170448a45d7875a2bdc21c8ae887d32a9c21c8aa2875b10f42238ae484570c1448a87150b82032c07a8af682f705ec0c7818d1bb63754516417b875a02840aa828f0b520d0c1698dc71baa0c7c11588e70b4a268c0bd43ad845602841478067012e02040aa805d0b4e16941d68d8d015a17f4341860b07d23c042ea8ad915ae2b3c6a58ee50acb159456845d5851e239c033809702aa169c2d285a909823bfc01385d5060a244438a85251dca2b8a2eac05d1df913062d385a50b522b9c5558afd1a960c142eb8aee87d3020402e822b01420a3c1d68d8d015a17ec344866b11ce025c2d385a514c2130446a43ad8456028447380970102055402e8a2b13ee02b42fd86890cd60eb454f8ad911ca009c56843ad8bfa1a0c33185fb0d12185405080970102055402e8027075a0fa400885d4898308ac050828f11ce019c04b815302aa169c2d484c101e2032c38a87690b8239c2260c5ff0d0219ec25c80a111ce025c2d385a90bee170448a84c1060a135c52e4a61845628ae77d80a08ecf101c3a3422b81420a3c47381550b5208ac6ea83431b8e376c169876711f2268c2e749b394623a0c53349a38102017454e8285015a17f4341860b14561f1c09b8a6091f3111c56148638b8a06ea3b3c22b0142055414785a906860b4c6ea8ddb0102017430185cf1d4e366c2208767050a02b42fe86830cc6182c43148e586e20faa431c3ad00220dc40968a328ecf02846e388628c0715ec2b883ab0892122a115c6030456063c1948445159d08ae30180a111ce08ac4fb8097010201742d385a5015a17ec344866b0ece235654f8acf15b2352c7498ad08ecf0284473822b13ee020402e80ad0bfe1a0433d8603012e169c2d285a915c2130c3b383050f1b24442a489148ecf2aac2228aa28c07180c303c18f031a28b2301c0a111ce08ac4fb8097010201740568ea70bf61a24335860315ae2b642208ad106e238c2301c0a111ce08ac4fb808100ba02b42fe86830cc617ec34486151d4e025c301830502ca0044517460391ce2aac22083e98bfa1a0c33188e71c422a92115c0a111ce025c040805d0892110c223832904562b3c5518ae3060a0a0c05685fb0d121854315866b0ce10ca60c7819115ad08ae040805d065202b411583e905062b021f4c0a111ce08ac54e41b5889616ac0d384d709ca06d2194c22b08860984560422b8886112405b80a1051e239c040805d0456049c0568d1f14c60a0c52e422b889602844738097010201742d581a709ca049c05681b509ae2b5c1418aaa836b169c2d285a9121a266c4cb822b06522a7a093c5fd0d06198c2fd86890c2a394c517812715a102860aa857d0ae216a478180a082f7155c56c416f82aa0a442d4833f06a2375453040a1812e169c2d280a102de10844fc8e79036a38b20b7c16f01422b4c040805d02f62b5c764843b030a27e470680ad0bfa1a0c516860b1e1105ee0b780a115a603d404b808102aa01742d385a5032205ec4fc8e0d15b202b42fd86890c2a19ac0da8acf00d2352c568856501960a3454f852507d60fa400884b702c115962d385a5011636cc3b041b595b62b620bdc16f01422b4c04b85a70af215c42d28439087a148c5548ad8814305bc04b81550b4e15f42b885a5031e0284210817b099a27e426781b506d2352c1778dbd07ba159472182d511a9159603585a715ee3bfc57d8d0d0c0e26cc53886871e190da62d3842102aa133404b85a51c462b9404683fb1a1a114c3c68820836b169c2108155099a025c0a985a50b520eac2198e2315ee02341fd8d8f08a60a3473888f882f7169c2d2817b1d7a2bf4219842f1cee3aa20bdc42113f102860c7816f01020174050817b13f2383405685fd0d06182c54a80a102de05ec0c7808100ba055404b89f91c1a02b42fc86870c3a169c26684cf00d615f42b88659146a34341778a2111ca0f740dd417b812e169c2bc85710b4a11142248ad51d9902860b7809702aa169c2d481b513f2028454b8a931532170407a89150ece1da406583051c0502860c7808100ba05bc0da89f91c1a02b42ff86810cf6025c2d385a50b5205ec1d58d4b01420da418289110c0624521b4c06902aa0da457a8aab0a9b03d434f4369831e025c261416382ea3aaa050c18f0102017405685fb0d1219ac3158615012e169c2d48af70aca0e0c07a830503aa004c1f2871502c608b42008093048a))) (q (q (ReplayFast.packedGroup 6 0x9e05080db01b2035c04b817b02da009c72c86131579009e04080970142029c0b6817b054e2b6406d815503fe0a3c033856511aa036406780271b1e2b44472815b0cd90a9e0b6830502aa025c05080d9019e036c0bd8027019a07fc2d485a70e2a3b5c21c843b14d907fe0ff8a7884c3169c2bc85710b4a148c4cf41ff82da089c0aa80970142036406780db02f6009c06b85a70b4a16a4182891103fe0eac6a582610bee14942608d0d14d109860bd821d153107fe2d485a7012e05b4182817b0af215c4291890e82db028406c81ff1d822a6c043816d04c107fe0aa80970142036406780db02f6009c06b8d9103fe019c473828f15563b3c1d641ff8142033c10e8668804f169c2bc85710b4a16a455c8ad315ee2bcc18285f712222bd42928aeb121e352c22080270a4505ee05080db01b2033404b81550b4e16a40bd843d13f20e0c7608ab1010e0c1438980cb053a09820bdc0a101b6033c06c80cd012e05542d385a915722b4c4f88af305260c1404387130196049e2248e38814302840bd812703fe173c2e986030432390a0ffc12702f610846c9412782f6028404b85af0b4e16ac2d285a903fe0a9c75e86030c4a049c1828911122a153c57e8d0d06ca29c4154c34711d9049e0bd82a71d7a049c2d385a51cf22b6456b8d4b08660da2153c17b054e0a742d28e68854f0aa4153854b0142025c2d785a70afa15c42d585d50ce23b14154467182f60aa410c8e408cd70924439454b83fe05ec2108127012e169c2be85710b522b4c7808305152628d416a82ef11610aa60bd84211e0202845588127157207fc0bd80970b5e169c2be85710b56152c154842d157a1756686836507bb0bbc152c3dd0549152e0bd8127014210ac2188ab70e462af20ffc17b024e028404b85af0b4e15f42b885ab0b4a175475e86030c4a19ac219842f0a96022c0b686711a1a0da41b281ff1a960bbc56886a9868e0a92338c5a70b4a1b5a335caad011605b46e2462582f63af409385a70b4a2bdc57a8433085e0da46a58aea8c0737a455f45d582f6175454f86031cb610b47798aaa8c0710c4778880f1555175621086a887072ae454d8299126d05ee11280a102f60f6c0bd831f024e028455c8547087a3b6a0bdc0a1012e020402e8ab1031e05ec55f828b015a17ec2fe86890d061854315866b0c160e0c15485d511ce367c54d45d59562063c7508a8887070284558818f010201740bd8abf051602b42fe86830cc63bbc55f417b8142049c55c843d1e02049c0508ab9087a2ac40c780970102017477680ad0bf61a2430a862b0cd605ec15486a9153624fc338417b81422ac40c78127157224940bd8a9a824f028404b85a70afa15c42d285a9024e10842128429084628441c18aed1b260aa43018d4b15a22a442ea8ef28c07109431245d585de28cc202c30505aa22c2154c5a70b4a1b72093c0a1024e0aa42e98d6d0ac2028409382a907b7174c13042a987b61584093840511ce27dc040805d07b617540c780ad0bf61a24315861502a60aa2202c3db0ac2049c6e283da85532ab473882a887b702840938097010201745588abf07b6063c145808b02da02b454485fd0d06182c7504127824e05542d48405053e0d0c3018f0105be23e2301c0a10c061e346c94603956a111c6c94405824e028404b808100ba180c3cb88e71e02398c2248443088e0ca45718acf154602b42fd86890c2a18ac3358013080a0f923cbc60714f2020402e81270c0609f405685fb0d1218ac30a8797060a0aa23cbc1270c061e342d2855705323ae23c6c4470c4b0864547460381422ad4223894704c3087454441278142025c2d385790ae216941d5812704c2174c56a8d6c84c3028409380970c06239c1ed878d024e180c473809701420982301c0a1024e020402e8e0d045602b40c7890315b108ae2fe86830cc6377a093c22b0b4a26a4050822b1e02049c0c78e94824f0284040805d024e3b4c05685fb0d121854315817b05520c14153c219151905ee040805d01423b4c05685fd0d06198c2fd86890c2a089c04b893f054d049e050817b024e3bb413d8a8c824f05ec040805d015a3ae4493812682f702845588a9b124e05ea115c0a1012e08ac47386030ba60f6c312878d831e1752312c097014208ac47386030ba609861ed89f70102017405685fb0d121854315826105520c142eac56115b10aa604b808102ca003c154822c87b7169c2d285a9127e1e3455f426195361584556422b8756028404b85a70af215c42d2822b0a4609840c7819115b2158455e85d50882267c2928e8484c3028411583db019202040aa805d0b5202b413085fd0d0618943cb834305a6395c7714797814208ac1308227075615c42bc8523012e1e5c10c8a8d15320c147124797875615c42bc85230b4e16a449f890e8c272ac42fb8abe87b738341ed8d6c84c30284064822b04c215846c143cf879e2ab2115c0a1089208ac0c88ec684570284309822704561e5c1408a888457055406485a904560cfc22189e11c022a42309c5a9019202f405080810b4a3afc12181d90c26268c13d8d9c9347032405082608c27110c02e80ad0bfa1a0c33185d50432394c54845d5819209866bc8a888457110c0508e3502f70284040805d1dda098405640a1812e05542d385a50142019c473828f02f6108411585d51b32) (ReplayFast.packedGroup 6 0x272c5688ad901da149456082a703fa0cd426684e7079201dc025804d00921f641398a7b13d6092c3eb4335804e272c1d580690b4e169419a83ff079201dc02580490fb2211a0fec44503f90a9e076835b02e305240e24091854e02445488a3300c2075407e82d50c520802048c3050afa15c417782a70b4e16942d4856501da0244249891102e2149416a8a9889830f8c26082a50bee0d6c56543e3892a0f9c16a8a9681230c142d385a50b521bbc37888b111720f840b8852507c603f454c81d50cb204b430686810bb218bc00a822d006e0244122809b13e917563f583250ff9173e2d285a905aa05c448f4565804e16942d489c3137623ec4ea454f82fe0fa42be857105de0a9c01385a7138a2a7c5528a87144e2ab403280ed05aa10bc1b483ab065a19642a78d0d0792297406889e50ab7012403b454f804e271407680650b5a2a9c06a89e50092153c20b83c700ed153e024808701da0272196c5a715560cb42a5c5c111b10da62d385790ae2148c24988d282ff15f42b882ef004e16b4149816f0ab605fc5248a4f137a290450f8a5100ca03b416a854b088e032c043854f06d1156e0b782930afa15c417785a70b5616b42d285650a9601a41d584470ab6173c77284cd010e0ef420d84e7034e17545688ec913d6101c39d45d58b4e16942d483050de21ca438a87250e1e0c941ef8ed10e19173e0b782930afa15c417785a70b5a101407680cb010e106c2e78ad1066a2b4c3b389ea8b9f169c2d285a9060a1bc438a87250e1e0f9c1ef82d5152110162be857105de009c2d385a9138626ec4e58d15080915960b782930afa15c417780270b4e16b42d289c5153e2a945438a2700ca03b416a854b088e032c04387030dfe153e20d83df0ded152e2b8857b1d86122a1ffcad714c6169c2d585a509ca2b4c26b899687f72bf42d584e507f62bda1f4ceaf02fd09861308859123d07f61f483ab087207f45688aef15e20c142e0891a83fb16ac27281fd15ae124c26041fd8b4e169424a81fd07f6298c56c84d70a4a265a1fdc5a70b520c142fb890d09ae29c21f4c3e915a22bbc57883050b82248a1f4c3e915ae2bf418285251dd10fa62b885790a4612541f482610a4a2b621f4c5a70b520c1448743db95a6037c53143ad8092397a153c2a705060a0454642a7854e2a7a1c1cac502ab1254564413d845a003c0ea81651522125454b403b892a135c25f402782aa36b401d813d02aa16a414d834305be009c523413d875a04f4782803a83ff1124780415b80ba056c056415d884210ac4a38ace82b701742fe86830c163a64092403b8b4e169401d8d4b067900ee0ad803b11ce0eb40ae417187b628ea0b6cab71536149455f415b824e3c0401dc03b02aa36b409ec0270f25025e7698e63153500ee013813d02aa01742d385a50b520e0c01d8a49145a2b6404481711ce600c407f8a0d0266025c04182850a4a2b441ff8421086e11040ff8ad7032a28da04bc03b02b60a3454f403b870605542d385ad0b4a00ec04b88e7051e36b40b6815d089602341fd83ff1dba3b5a04bc03b004e05542d385a50b52387404b808d1a960ffc526803102e105760138eb2807700ec0ae80c90706239c0b683ad82aa36b20b6c027027a05545288a571b1e36c20aec027007605b405080c9017a0e0c09e81550b4e16942d48e0d1d4a175c1158171005e03dc07f824307d214940ae8d4b1b1e2b920aec15d03fe10e4571422b94a210e4526416d819202f4013813d02aa169c2d285a908763b342208a5115d605c4292802f04862a9a04bc38302aa36b4013813d14ae29044c98db0807702f41c181550b4e16a404b816d01420eb4473840f045605c407f88e7081e028406d842100ba152c04180ad0bf21a1c2f2855d01b6017451d8a1d007604cc036454b8aba2ab21d6c09702da02841c18e0d075905b606480c3017a009c09e81551dee3b94220816d0a4a2b8a1d6c0db0842032405e815500ba169c2d285a9045605c401780f701fe090c0ae83d51a96396c5478a311426020c16a81331c1505762108027027a01740ae8083015a17f4341860b0a9614945488a33075a285a2a5c05d147628741d68a9882bb108406480bd00ba01ac0ae8a87144e021416a80ad1c223942115c0db0842032405e8027027a01742d385a50b52293452b8d4b1b62293c4578255047e021451f89dd048a02b401e84071c4e026204bc0c9017a0e0c013813d02aa169c2d285a9045605c401780ff0486103c75284410a96036c21080c9017a017404b815d1466285c041803b026628da2a5c193147628cc1edc525144d0eb616a8e4e8457036c2108027027a017452b828b075a239c6fd8db10882028411543ad804e295c09e8a4107b636c422083ac87b7009c4c943ad804e295c1d585710af2148c14580db084201740508a550b821e0c115c22b01590e0e2d28293024e155a1b4c5a70b5a0224043808d13ba106c3b38a4e854f0a1c54341ff804e055406d8dad14a105ee32f85e482df10f44fc415b804e05542d385a50b52292454f808902b505b601381550b4e16942d48a4d02b62a8a0aec02702aa169c2d285a9149e2a940adce0902e102860c981971471025e02e80850bbe394a013c1550142033406b80d901b6009c04b8ec114be2ae404383db053e10f46e1815c812f009c05080d702dd)) (q (ReplayFast.packedGroup 6 0x2842d785ad04e2169c2d585a909ca049c1828369092a201447f890d11da21cc04981af13bd049e2d584e51536279452e8aab154e101c1a384d71255026e776818f0102009c4e189cf138a271c03080e108460c140ea80ad0bf61a24315822d048a092412389b51382021c029812701ca026a093c3050b4e16ac11580a188923a5a048c5710b4a16a42bd8091017203140c180a11492293c520808500c20a1c6e583e914ae22bc12a823f048610bc51f89dd048a00740218127013203446bd825a824f009c4de8409080e292c6878a50814302845468127153e22bc10b8a7a824f02842b28e7915b238340488a8d14a62b4401389cb039e060c05980bf0afa15c429282ef024e27a40ab83c90ab6018401389cb010227ac06880ad0bf61a243158077045e01341258a7a82af024405081cf151a2b442b28ad90a4a15f42b882ef024e27a40ce8e791c1a294c0308027139602040c180c7016602fc05c85790b5a0f6c05685fb0d1218ac117824502ae012404f84170a360dcc1e383c282af2b4c56885ad0b4a27ac20d840702ea20c2093c02713960694560814906b60be2050c1cf0122031405c80270afa15e42b885a50b52159405089cd15222bc41778a3305aa049c55282430066146c685855d15d5049e57885a50b520c1445e8549117102862b28e0d039e024406280b90afa15e42b885a50b520bbc0bf819d024e22bc12a8243006602842608081004e169c2d289c3137627544df89c1136a018416a842f008605d406887f71c520f7c3f840a18b52024406285a50172049c1218033005e007411f824502fe067412a88af044e15f42b882ef0aca073c0408183018e02fc2b485790b5a15ec050841b0a360f0c1e384750a9e0eac13082d51526055c33443ab864e21740ac87d9054a35fc08e432d95ee27d42038978824f02440bf819d0afa15c417785651c1a073c05980bf024e0cb41e4855b07550f9e2928e9a875715f42b882ef024e16942d483ab060a0f9c2928e7d101223cc3ec8d7f1ae50f9e2d48a9914e227d451d82d502ea1faa1d5c5a7150e27945138a5d05aa05d424987f0865b15e42b8851b07ce0c1471285790ae2146c2d48a9914760b5445b417f8afa15c41778565039e0eac04880c5017215e42d285a9034a0cb41138255048600cc0bf83310983146c6854331804e169c4e189bb13aa34544e982d50a9505fe1d585790ae2146c0bf432d865a0c142608330865b2ab45438a2705aa0cb2198c5a70b4a16a445c88b10a4a0cc20b1c02713aa34544e989bf0bee271412a816313690fee24a85f707f5173e2e084d7133515966e5809087cf06745538a5d150e289c21180df0cb109862d48a21146a09844ed43698b5227cc5378af504c305d42038800845716ac27280270b4e16a468a89d3139e26fc0fec4d71219073e0408091018e38644fc8e23039e2b445468ad9159e294c1b88a2d01fa07f42928a9f0bb622bc53d804307cd07f62b880c713f215e429185a50b5209820e7c5710122031c4fc85790a4615f42d285650122031c4fc85710af2148c70c8081018a02e42be85a50b520bbc536819d0ba208ac11388af047e090c12281cf06d2173c5478a2514b619a4539837101fa05d402180d1002a07f404a45cf85aa085c51143698b4e16a42e7422b8ae215e429185a50b520da41158a87060a3a2a2e8c5710af2148c2d385a9153228ec16a85cf916e234c0ac87f48acb2a4457882ef14660b5473a88e0854f0c1450c422b85aa173c1828a26824f009c4e283050ac9024601385ad0b4a16a4048808b04aa0a34121801d004a049c1538a49149e26f452b89dd01da032c2e883ab1dca175c305822b14aa106c20385c112f91746048808b0b5216941468243004a009c15389bd01da032c0938a571482293c52482550afa15e42b885ad0a460bbc50f82d50a9e238c20d85c108762952153c1270b5202442d2808b051a090c0128027054e272c56c80ed019617441d5855d11a917460488227054e176c4578a7b00862a3403081271cf22b4404085a90b4a022c1468243039e2b3c1b88a2d01fa0f9e00a85d10d12198470742a78102049c2d480910b4a022c1468243004a08fc1228255115e063c15385d707ce180a0bfc5ad083605fc303854f05aa1574549460795320b54303460b81da0eec03b46078b4e2bdc3ff8331080e232a301c027014227322ebc0f50872032a1f3c091011616a42d2828d04860094153801d01da032c1dc80768143009c4ea842f1386018405042a7824e38342d480910b4a022c1468243004a09542be85711c460bbc53683ff054e2a445198aeb13de035432c42a78b5a095420d808b115e0a342d285a9047e091412180250102063c1f385710af2148c7118e19044e153c2eb8669152629cc20380d500862a2c71482a714b5175e2d6841b05aa28d44ed840702ae0c9c4be454f8b4e169446988e107be23321f3ce231c32009c4e680a107ce0ffe07a843b01950f9e2b885790a46009c2d389d51a2a38f44e941278122049c2d2828d0aad07f64fd85f082ff16b420d85a70b520f9c51a89db080e23fc4ba83271195028601389c3139e27044da82870086101c06a809993a20262048c0910142181c1f440a182fe292476180a082ff3b0c19440919bf6009c2d785a70b5616b42d2817f07d2153c19e80690122) (ReplayFast.packedGroup 6 0xa642d2808b04860764048815715222adc1f1c21314fd055e04885a501360a6473585ad0b5e169404582990b5208fc12181d904ea009401381570892032c07183d7138d055e2d585af06ca169c15683d701c6032c21e84e507c62a4c52d8157152d0f8e2d585af06ca15f42b882ef054a12541098a8287af009c72589c2855b009c2d385ab0b52271c52f8abd01c61254065843d09ca2ae426b8935121a0c8c4cd409b8b4a026c0638dbe84b7024415683dd080a095412d42ad8b5e16b4138857d0ae20bbc01385a7138a2a6c5438aab144e125416a836910d20eac71741ad879201da04dc0911dda063c0408027013627345488aa500c2075418281ad045601240e68ac484572a9455b8027139a16bc2d385ad0b5209c44f7824901a621cc11688790c561a242fd80ad097a2bbc6868aeb083610944388ae3081a21bc1e38adc835b2a941828027139a019455b85af0b4e16ac1b28a69068e06b407180490372112426684e700ee15e42b885a50792154a0dcc5a70b5223b447b85ab15de12ec27188ee835b2a9455b85af0b5a16a46f6409b8122169c04d81ad1a1a06e412a83dd098201242e8813d84aa0c1407985a71a1a3bb40c78081092a2a5c030813d0d1217ec322822b015a0ab42d38d0d031e0f8a115c5a71a1a2be42b485a50b5215ec21583e107ae2b9c48283c9082a34f456f8479143611c4485413d81021854315822b027913062d38d0d08090f7618280911dda063c04085af0b4e16b42d285a904e20f74260824901a621cc3678875092a0f8454b80ad03aa3a421eec0270b4e16a468a866b1369095618280f30b4e343401385af0b5a16a42bd89c7157a019424a83690e2a05241d5826d14ee21cc12589e70092027c6f880751a1235a45048ab3157611c448341b98b4e3434776818f004e271454d8a8715560184216849506d206e40e8c049039906e601389c50292169c6868aab01e602044f280d3015a17fc340867b038e133c25f41ad813610f40488eed031e020401385af0b4e16ac2d285a906ca06b44e18a871512296c03280ef060a0d1c06e870b11e623b41ef83e1092a23ac0568a970bf2133434384cf08a618740dc81bb02e605d40978a0313c6014403a41ad8b5616bc0488365013610f477685a700c2074426684cf0aca03a42ed8305035a18041ee860304aa0ab43034601804e169c2d285a9137e38cc1a388f311da0f8432c89ba835b024404d806103a23bb42d585af06ca10f42d384cd099e15942ed830501d2297c1ee86030c02181c0d881ad1d3e28a2303c5a50b5223cc1ef88eb08a623a2301c57d0ae216942d483e111e60bbc73e4601804e271c12ac1d5060a01840c7808104a9176e2d3843d099a133c2d585af06ca3bb42d285a9153629741a380dd07ba176c47983e11dd5176e0c780810afa15c40ac81b90c461a042ff80ad07c20bbc461456580c2063c04085af0b5a16942d482710bb60c140ea86010aca180c4ef824901a621d411683e11bad180e18285650b4a16a41a380dd1cda23cc12483e10c0d180618285a70b4a16a452f89e701a205d4404880507c2196451445db831e02042d385a51536279452e817501a60d1c0dc88191026188c1f08798889717fc05641d180c216ac2d7809106ca3bb40c780810b4a16a409381d1060a112c2ed849514de0d1c06e88f307c202b42ff86810c920f8e1f18dea8bb716ac2d7836507bb15f42b883dc889715f42b88abd055312541ee41d1811e16ac2d78365089615f42b88a9b14ba074417786a8824f16bc2d685a904e2049c18282a90aca12545378de113e515962d385a911da21cc1a3824913bd0aa62d385a914be279c55e8175092a2012093c5a71536279452e8aab02ea0d1c24a88128143009c2d385a9138a271c4df8d15060a0aa204dc0910136049c54383050142159402481cd151515965448a87152616bc2d685a904e2106c4f18407049221c2050c127150e0c140488a890b5e169c2d585a906ca296c1a388ed092a028454b41278122026c776818f01020184093854f0bb601242b2830503aa182c1228603045a0734318867d0c022b1c2118e3e8c1703ac6fe45538a3e154a301c1cd155d15967768a9b154e03842b245db8b4e3bb42d785ad0b4a16a4138841b0bb60c143018ab913e2092443a887307be21c2301c4230c06279c07086078cb2276a301c423060a16a406a84070cb221c41248a288bb73bb454d89e5154e034c2b2c4231dd5153e0308eed031e096c2a7830503aa176c57a84230ac9176e12d8049092a17460e683688acb03ac0408abd01c2095612a80ac8a9f01240328aab0a9712541b482618292397a12dc5af0b4e16b42d482710836096c18284c104c22ae457a8249092a21ca260c5af0b5a09c42d385a913ce27cc24a88731c5e0da41d5c04d03990da62d7857d0ae216ac1738361054909862d385a9080e21c447f8249092a2af212dc5af0b5a09c42d3857d0ae216a454d89e515562a9c24a8407110623fc4ba8e2f064e01340e682e71195049e048809b1dda16bc2d385ab06ca049c05080e300c2063c040817f060a07540e782558bf61a24315822d045709146fe41cf839e2ae45358af501ba3a8a0e7c423015a038406f8a5e82ff16ac27285a7153629745558aa702af0d1c24a84d71269049e2d585af01220d942d385ad0836))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a40508ab714d22a941a3830511ee23cc0dc81ff0a922bc2050c5ab0b5e026c1b2809100ce02840b180ef039e0c140ab81ad0122026c2d585af06ca02840938163039e0c140ab81f701420c140ab80ef11ce16bc2b485790b5a343c28083310483075c0fc41f78b5e239c2d68271060a15a42bc85711a1e146428081f71c4a16bc2d682710b522afc5388e2f1cd907de0eb81f6839f03bc2d585af06ca239c0338a9b14ba0d1c19e83c90ab629742d3840513c905fe211842f15ed058e048809b0b5616bc1b280a111ce049c1e7830502ae058c03385690b4e15f42bc85710b5a16942d4817f00ee01cc19e8445078e139c2ce84170a0213341de80b9018a082c10781d705d209b40a3809f0fb20cb4292880882ff169c2d580b3016e3a5a0b1c17f07f60c1455e8a6f068e152a093c0910b4a0a74732812682af169c2d685a50b52012c024804f0fb21074402880907be2002093c09103fa0a7404d85ab0b5e0d940c788e7012e37ec0338f01017a031c224812702fe090415681cf0bf617f434486830c2a18ac331801311ce07f41208255075e158c57240a191ce009c4e380a103fe055a04dc1630122009c04d89ca82c7058c01389cd013602420b1c09102c6096c04dc0ed051e239c03385af0ae216ac2d6857b05720adc1b1809b04e601246d7807705e2083c130c3bd090d096e47380270b4e16942d489d5054e27120b1c16301220a3c73042558856108c57241b58b521c6a0b1c09111ce37ec01385710af60ca40b189cb15a22a7c56b80ed092a06d456c8525066a12020dacad7085a298c473816f03fa2b4c1ed8acf036a135c03181d1815a17fc340867b097d058e048828f11ce009c0b189cd15de2a94076830504aa2bc42e0891b057202444738aa514d2009c4e685af0b5616b41b18261013627bc1398a7f02ea092c3ed416381220a3c12d816301da0ae40768329051e239c6fd85af0b5616b41b1809b03a20984154c273056d0986076828f00ce15e42b880491b5e01dc17883c90a32083a0e8c2a904c229bc06f842303a10aa657a83fb154d07462d584e5081e16942d481d104c22bf455583050a4a074c39082339bae08ca130c5ab09ca169c24a83fb155a173c52e425b812209560fe8a6c848316ac27285a900c62a8c5738ae514ce0c1426b871683fb111c4a341d18b4e16a453a8a8314b20c1424a81fc8137019c0268d4d05e22262048c0910136290410d8a44827b013c684409b8136024409e416d95b2157c558413d827a2a320aac065009a01da09ec21b1561026e04885a70136154c09e8d0d02aa2adc72e8af082ab026c04885a70aa604f468681d102aa05b46fa80910136154c2d3813d1a1a0744120815482e33434702416d8bb62aba0aac0910136154c09e85a71a1a05b40e8857d0ae205540b882e7153a08b62d285a9060a0f9a0b8c5a71a1a06740e88e0501d605c20e8ceed031e020455f8a9915ee018421180e1015a17ec344862b03a22b2c013825513a9074601389d501d602045568e7103aa08b412282491bfa27d20b6c5ab0b4e34342d7836103a205b4120c5db1c0a052403283ad075605240758065011616bc2d685a50b5209020b6c5ab0b5e0d840e885a71a1a05b472385a71a1a38141d584c082db0a840ce80270af215c42d285a9138e05b449f806501d61c940658e25088a148a0e8c02713aa159455f413d8aa6026c0488027027a27345788aef0b82074412a8ac483a3009c4e6826107562b1209ec1d10aa6009c09e82a913a62b2412ac0eb00ca022c2d285a902920eac2fc8072827b024404d855304aa0f8c2d385a50b5212f412d8a971556153c182852507ba04f4488425b8122125412d8368897b009c4e28d150bee274a12acabd04aa12542ed836887c7009c4ea8abf15322bf424a8369075612f20e8c5530122009c2d785ab06c207444e68a91156e0eac1f1426194fe2adc2d785ad0b522a941368305141507462d580910b5e0d842a9809b004e169c2e8860103a2270c54b8065092a17043b282610985074630085db00c2130c0e889b91c95130e21785db01163bb40c780810b5e16b42d285a907ae030405a84c302920eac120c2750482007403944c3804e34544e98e4d015a17fc340867b098518062ed802713aa15961d585648bb7022c01385a50b52271c07581490756176c2fcc01d00921a2c12045db804e36ec4e345d18b5602442d7825b06c10cc61368dfc84b7026c2a9857d0ae2096c17781d106610986024826084b7096c2a94255804e271c5448a9b04aa153a2a9c09b012216bc2be85710b560d942a98a91156e2bc4534834705de28cc74082d50a92231a2a9c5ab0b5e02441b2857d0ae20bbc2a94565897a2a622a9c4930549152e2d385a50b5223b447984950a4a2bf2260c56104262a0225ec213150910160ba849310250f5e04585af0b5a16942d48de3047d0aa62be85710551055e01385a50b5227544e289bf0a4a0c1475a41558b4e16942d4816d127e368204dc091004e16bc2d685a50b52026c0458299047e090c00e802503b209d40ab83d702aa27341308ac487af169404d82991cd505562d685af0122169404d808b053216a411f824303b209d40ab80e5004a00740658449080a0f5c130815506d10f5e2d482990b4a022c12181d907ad101601389c70a962af20abc09b0b52) (ReplayFast.packedGroup 6 0x3d415c45ff86b216f22fec03900d917ee29e83668bf337bc6e64539809614e20aec62d1c2605722fbc35705221eea2edc4dd0395176614881a307fd175e0d185a28ba315642ab84f106cd173e22e8d688b8b17bc30f454b8892152a2d1c29f1a5d168627583668b3f33e421a8cf68b3b0afc183457d859e18dc32883488ad3076c0fc45659a7200522adc26904ce16f21aac3550b79154e01983a683bb14f40ee454f89aa06dc2e28e448a970a7c2ac4539828e36ea29bce451d3a0582176c18d01fa0bb229ac12f038914ce01281f28a63111c1b9833084df063407e8e4484d709bc2dd826a83bb07cc0ee83668a130a7c19f450786e60ea2282c5e900d90de61bc83770b090b5e16782d70c7218d2281c6271a7204b21fcc13707f114062cd82ee85db384c09642e585ca15dc17644e581fa04b20adc06702b5026603f80988907120c24244c381061f0a260c42d1c1d12f60348d6e8947161c6a244a180ae3522048c1870121127e03485d6893b061c724449b884a28ba249c07f1da912062d38d3480db0174036415f8102057a117c083045d0586040816082cb02040b243b180c60ec204ac07f01290ed603183b48767018c1d9420180c20802096c05f025904a602f81288257017c095412580be04921f2c08507c908c6041823088f7161c69844798d0e39fa23bc6570ca911d6326867e882f193433b440f8d0219ea202c6810c450ff6344865a802b176400a43fb860a063c141832a87f303f402f8da887ef019c6c343eb8b26359a11ec08b04790fa60458d5287cf161c2d143e38b0e34a21efc5871a550f7604683f6813f021c04f43db8b12140a104c06704110f3e04683f8878702341fe43af8b4a14ca108c06704210836033820c8417019c105420f80ce083a121c08b048508ee045823a847f022c11f43ad81163412188c5a906210e0e2c5847686d3169c24e43678b4a14da1b0c5a7093d0d7e2d384a0866b169c24d433180d20f0a03ac06500e901ee032807a813b021c04e432d8b121402194c5890a110c5e2c4850486271624283430f8b1611ea179c58b08e90b9e2c58478855b169429a42a98b4a14e2153c5a50a6101de0328076854b161c2d0425b8b0e167a12ac5a9062d08b62d48312845716a418741ff8112340a0b5c08902d505a6044816883fb169c251409787aa025a0fbc04d1a45073e0338cfe837b009c4ea41b9804e273a0dac027139906b601389c682ff009c4e24171804e27020b7c027137d05b601389b482c713dc01a415d831e018416a87c6824f133423284a0815b19f432540a186ce16d41af409780260a442d48d950afa15c404b82ea813701346a64097802616a4148835105e60cfa048c0f902620492039c2f1057100ee04481a107fd00de01389c88027346404888e70026293c1f481fd149a018c21583710076025c5228a49148e009c4de80eb11ce290c1418dfb00ce05241d58073147e00dc024804f048e27745258a1f01a610240c98098812f239c6fd8a49147a06240fe8a4d00c6290c1418a4501ba377201dc013149e024447383e903fa29341b8842b1492290c1418027137a37ec03380ed02de294401d8a3d024e01240398149148d00ee031818901be3772009c0131582004c048803b012e2ac401389cb01d6239c54f8ad100ce16bc2d68149075601cc53d826d009601240278247141a27ac0508acc812f009c4e580eb11ce019c2d785ad015a05b4139804900e60524560401382c600ec048857d0ae20574009809705d2026c0dc8aca81370a742be857105d20a947308382812f15a42b885ab029216741804013807605740758163060a0244473809b012e063c6fd80670b5e16ac2d685a9068a0d840a483ab00e609b4025804902e206d41698deb0c96192433e86810c3619bc3178013156e285c4f78e2f02f21f2a009c18f0b4e06b40098d0d02fe124c1f587c8836b15a42b885ab0b3a0bfa0d6c305031e3aec24a85f70f9105c60ae809100ce00ec07585ab013616bc1b0814900e6224c024804b003a239c1d5834502c60c1404b818f1bf60a740fe8209036a0b4c7308deb0c8e192c32486830cfa1a04331861b0c5e3aec0b88a7f03a608aa0b8c18f002610b424a83af11f9057604d803b0122239c0ae8027138e169c4ea81710979058e01d809111ce026c0338a9d004e27140758aa5153616bc2d68149075601cc136804b0092013c50389e51c5e2a84050c41d02f210243e6409b8076024447380670b5e15f42b885ad01e2058c04d80a1015a05b4139804900e605241748acb035a06e61168ac4835b0244033803b11ce02842be85710b5e02b42d6816d04e60124078807302920ba4147820f00ee021c0de8ed707760cf20b6c0f102af0a3c15b40a181e20a3c05082b8813700ec078809111ce019c01389c502ae012404d4157812200ec01388e7138a02b4078828f0b5e16b40b68156815b0eac056416d8122239c01d835b1539058e048815d83fa0cf2093c0f1051e239c2d785ad024e0d6c1d5815784e60aca093c0f1051e239c2d785ad055202b6033857d0ae20ba444c40a1804e0d6c4e4409b80e6052454e403b8122239c6fd809b01422b440b685a5053a39940ae8a63030a2ac406e88e7012e07f45678063015a17fc340867b15a63c04224803b15ad02862d585af01360d9404888e70b4a)) (q (ReplayFast.packedGroup 6 0x30c05f8069099a164c232848690e72d1409c8b128a07140c1004871864a35741a4886f88ee1a52434c0c101620ae234bc6ad0d2d20c6034806709d2147a3ffc017004a07e23b4cdbb003a082230dc5e90cca0ed4003806c8c3315fc2c181e88beb0c6c18840758092038c03a45f386ea0f720afc305049217cc0af8003001e17d22f9c61b0c323a342f984c3000a02523b1c49502c917d613c85f489cb0634272475b85020802350c193025914de0c680fd02e604c429b469b81c601da345c3190d151a5e34b86a102261a6a356c75b0d5a044435c475b821e0434371475780ce082c01580ca8b7b16a418c85bc8ea711743a7c59b0b091c462e68d428e07066c38b470189d20cb237bc03508c20e0c08b81c487170e2c1cd80348d9b0c941a543eb87d61e04352c5cb08f50fae1f586a5017a02ec05c808d01161b342c883430e0e1e2c19387790a221e142ab854919b51b3635287db01261de43a0854309d20cb41cb83950eae12cc3a746b5819e00e404c409381260faa1e8c39707a10fae35a84ab096a1c44357871481271a941f585cd1a4e024a0eec0bd0176023404585730b221da2049c3eb03ba1a9405e80bb0172022c36f86cb01261b343b186af0e020d0c3c58557108e1e12366c4ab0d95024e046808b0e9e024c36682290f0a14443bc46cd810e022c5c743eb87d61b343b886af094a1d8a366c3eb0ee212b43ab46bb849a2e3a1f5c6a507d61ffc35d8753094e1d6a35dc6a510620fae2e583ea8d6702ec351c02b0411077635d86a50d461acc0ac81dd0d991a8e04686a283bb02340438019011602246198b790452024c12587030dee0774611485d88a6139a380c08d01161444043802d003214f43804847864e1aa2418c4ad094a1ffc3a847698ab20aa2352c6a5108d1c0620e841b08a60ea237dc087011609c41358543101109862cb82608d771c0425686bb0df51b9604588310dca05d40bc8bc28dcb20c4043808b16ba05cc5bf46bd817602e4046834300251aee35784a50dfd1a9617b86a50052006408d866a8d5f023404488688d4b0bdc34e86a50d6612d437d46a38c261bfa34ec6af0d761a7408986a28d77043c08686e48d5f1a6435781110d751a9604686a5096a129c25686bd0c261afa352c02905ee006408d80bb0056082405c80af011a1c4435d8769038e184c352476985ee1a8c05780191b76021c044876910ba04e409b8b0e90bb2f045838ba705aa08645e3835117891da65d28b5302ea2e9a352c0bb0056082417b86a5015e00646dd80bb0172022c04483430ed221745d84769811221c416a886f0ed121c6586813b17b121be0ac8bb690bb2eac1828ba48d4b0b04044869d0d4a0b440ac8635174a2edc71d82d50611211e393885d0d960564423486988be0d7a42ec86910ba2374376486990ba1c1c05d802b011221bc104886903da1bb2437c245003200ac0f9485d8e0e1b7c42e83270f1521a660f82d517d5217618e808701161bb473381eb04e6150c3bc4859857209aa423c7ff0ec520c6043808b01122ddc60c817d1771206619387388ed31da419386fe901f02ec05782b8901300643ecc02b03f11a4e34987d88faf2f640bc8b9a8d271f5c5e38179170118f631e86928fb31f6460d480188b6106a3ffc08d01121fde232835e8feb02ec05782b68fe32e5c0ba8c5a8fb7172c12d47d9977605f45bd47d782e605d45b147cd82f22e0a3e5c4bb0e291f2619287288f8f0a540ef820a8f873b2c3d2c88102491e66147879683cb07940f385848f2f075c105479381e21e360cd80ca8f0703c43b3c19d01951d96146825103b208ea3aec40708062d923aacb6d02762d4a3a4c2a90a7a0f7239ec06909111cee07980e516d517d612480950bea1e92391c51504211c860c680fd02bd1c6e06d84230ddd1c5e045829701951c4e6a58d1b0a7a0eba387cd0716d11c2e07c80fd16a91bbe02f8dce8dbb016c01a46d789e616642c246cf816e02d42ab46c388660ed2338c43f0ce10aee0c38e1502550ad615d80b50569194e34286528d5308a42a48cb68d170ccc161822a8d130a441a146878b9616f2091c0ff02d1047e091801b023d1a0e36184b5096e12ac3aa87490eba117c6b4873c8d03172423d467f85e615fc196467d88be35a233dc297068119de2e582f704b519c61bd8330813f03a404f466f9ac615cc1ed466d88be0e0a16cc2bd064a0b62335c45d070519a61f9835e8cc7190c3428e888cbf166c174465b8b36121232cc4ef0069195e14b833e8cab117c179464d89de13b401a464b88be0cd2324c46506d1191e1cb82f286170afc1854645810e03940654631803607ca315c055013918a64688d8506ea107a311c05703f1065e0cb818d0c45065e0cb8bed032a30f20cbc193031e065c5f845db81e6176a311c191031e30322f6c623167a0a2c5a144c180be130469d812c8123010402f80d10c5202446f785ec8c5305f404a46278b1207e2312c4f1054d0cae13e83471d1e02b4195462384fe09f45a4403f807e05ee1da817b00d9187e024809c8c3b151420e461589e2155a2e2c0950b8a06da309c465098a0cd22d0c0ff033205a2288c53b0b41058e27c81628a17142c288858489f713ec2c2460d818a07121bec37f06fa1612119c08305060c14119460b85221802303c4390661180e22e82f28c03) (ReplayFast.packedGroup 6 0xb26164890e917b017c705432b83120caa260c05f117905ee09b84c11a721274008800302f522be04088ae869b0d347444a4f80b20e92329c653141904ce5eb8b4502663022526c04f00f1292e58c8c25042a30ba524c087011a1072523c089011a0d7a522c48714221212521ca07128d290632d8a3f8b06197a51ec5750aee0422176c2ed0c2d1d1e25384b30e8d057e069815e9477166c2434a399baa004a51bc5810ae60ba251ac5130b091e8619187a09467068c19f44ef89de07bc1ed4a318586266a4f1c59b13c5093e114824e82ff1314324416d835a05fc0b64a2f857e06d2516c0890116351a35dcca50d7631c2511c08d144528ae0d18310944f169c5134a29945232b45ca824b190928a65148247049a2e4a514cb8b049231da432c325064621920dac323061105c60d68013036a05c2513ca070e9f11943a74555824e0d820bfcdb90aaa09240bf4631805e18c2512cca1169a08646664a2386ea00d223cc00908f107ee14b8242836b16940fd81b4944314941174a1f9b2e004a50ec38107b9286e061873c9433266c32f8a178536082a509cc37068e3072508c44506610b662c782d8941b0c8c1a548d181fa23424e0c085085e27024fcc599140e161247ac9f911e9282e0d18488941302d4059833e928f166c4a34a07858a281a4bac067018225d2503c2c70069280e14e820a91eb23d419388c493ff0e2c4fdc59b08d20b1c2c2499b8b360baa45dc99b1176170a3d7c3210f5d0036031800c93f30c9445dc323117527de08081030b0925b64b68c97043a2cea4cbce7b0646265a459c2bf057a22ca4fac2af10e125d605f833f05c925b610d8225166518a64ba896c87db106c31483ed1a6527ce253893893e321bc2e149ef8b2225ae2e48d6288ab115425384a912d511564c084b312e5114622a8451019527ae2cb858511df13cc47746758cea113a4f4c5490556335a4f3c2f504b518ee31d86538ca60b424f2cda30909278e233858493c30bd415249df8b66358a33dcd470cf60c424eec4650b09276e274831693ab0bc432f49d3803a00cc1d24801810e023405780bd100126ce165822a93130224045822c89a7134c67384db18c1134e26a84d318b925f662f8ce509ae33a2165c2c9059600d238dc0850e3521464d9841c859f15044be41ed83da0b3a41ec851095a12c441e4851931212d442849d1873a0bca1e1c3750785273e1ce860289eb166427a85849333273c4cc84ab10a5273e25284b1109127364a089cb8962206a4e4c4b10fcd25de4bb8833095e214a4bbc4b7096225da4bfc05b00ae0b9a4b6c983095225b241bc97f094a12ac41b497f92fe12c441a49c7858609522bec3250af9271625a84a7095a210a4bac4a7096625d23b4c0ed0ed1270e00e83f68fe712b43f9465986520f6c1d08658938303e446842cf857a0b3a4dfc443019525a618c82c306660c42414c9bf12d220a4257883692d312c425b8968937f12cc25684b5105926f6029809c937720fc25b896a8bc30c942f049b986f610fc1e749b589d21f062cb8584835f06bc0d487c09367361421b841e835706ac40b4687863a1a1a2d0c5a109c526a61468242934703bc03b499f88ce00d24cdc58f064a170a291c5970a45265e6ad859c8533110c14c8243006636124c9c469006925f61ca87008bc317846ac496589d2164428c4963997e314c26b8cc0928f11a42c2448b8afe122a49fc57f021124de2348108926b044c6ac834d8ca60d32495c01f03f11a1e2c38686924f114c26f47b3874207c418942bb80be0aea0d5c1ab0f65186e0ec81f886bb0cf41ae415f84fa057a2e2c0d10b89153e0c5854e8467063c11945f981ae17e2260c0db0c3504560ca84c081c7021c07140fb81f604523b4c28f0ed11d8e0c887628ea7162c3a9479385221e4a261c28309851f8e0d087e291a70684469415781da055a391c29d0e4524961928d5c924703a404e45db833a176a249c0cf0925120601384808d37012434d43df85ee0f7a1d6c29507591af62d486bc86170204041830a923f1114065491b83ae082248ac28f041d2446017801b03f1003676c8001001a05ea487c02f0b5209546b2846502d524360eb820c921700341da49058b02147a3a4c749075d240e2c182ea87630db41d848ff889223f60d184cc8eb707543ad47d780ae04823e6c7d7187505f60be87cd183923ee4b2854912c5168e2cc84e90a31038e03280e30b45187e071861e91f3117c1b448f78342048a06ac0d508520262477c4f5006923ae1a183410632351a11ec1df047923a615a828d04e517e60c681370bf20fe21c2c04707091f8e220849909991f563ea81ed0fc523962cb851891c70a3c10548e19d3a059246ece1b076923560e387110389234e24c816a91a3061c468417d82fa05cc5be48d181ba1bba466c5750b060bba465c187118f03e47224533802e14ca3b7c8750edd04560208179022921a62cb848a8bff12fc23a861086bb21a41ae85fe9187008c00b811a867b01a419e41b594ca05fa04bc097036922f63328e1b1a72387c0048e44917313a41ed45218afe15cc243451d8a4215cc28e48b787e60a9a457c18d1ba1220e0ba8b048afb0af42be403f86da00fa37cc4ad0df1030e06180bf00d2220a44cc069112711742434883890e119426646158a3e185429048758e7a))) (q (q (ReplayFast.packedGroup 6 0x9ac15581f8804f024c1118225043a02ec0578019011600ac04480270e4e073412789c707be0acc0f98c6b05be31e2127c093043a088c0138727039a02f405d80b9004202bc35182fb05721f420e6c6ed011225a418c8707063e1e2c15e858f05ad009e0e687850126088c11280270ef20b8c1a484590dbe093c319868504b511662c4844d8a861c421a4c7370dda39ec31b8651089a0d2444a878a86930c141a4444d932e1e2a171c6cb09621dc212dce7b0dd9073628887788127096c1718093039a1e042ca896b0d663584226840b8a82102a226c0bd015e1164398876b0e960abc2268b3e881720041ca8a4885870b0c51642e384b60b8c04943df81160224161831485c702ec05782b91ac21e0212dc093039a168c28880bd0176155a049c1cd0aaa024c3fa80930116022412d83eb0eea0c541a885770fb61e0212dc80f012507f64418b068127024c0fe825b017602e405780191b760d041ef87808557021c04585430a71096e0fe8093017602e4043808b01120d0447585770f020b8c3ed835304361b145808b1702ea2c7a0fec093017600ac10480bb0172022c04481fd11d5024e0e686150126102c23d86bd0a2202f405d80b9011a021c04580890b6616d42e48271024e155c1b0896509761c24370878706420aac12d44bb8db60c8c04582ab0d52331c3b684bb0ec1102e049866f0d7a144405e80bb01720234043808b01121c9420585b30b6a172413881270e321ca42ab86d106c21f2c4f4440b8cde358c2c8871e812719bc049840b0e1919be0458089045a1dd42dd85b50cdd102e04985110e661bcc36c86d304521bc42a0872b10320234043808b1722102c65946f18da6144439980bd0176023404587390ba2211a337c019005607cc33746d9810e022c2a182710b6a358c2c887308127021c04583190126150c18e82708c2b1e042aac0af004202e405e80bb0d4614442ab851c84b708a465341cd84b61bc40e64539863609c20e6c1cd0ef107f62bb890483bb021c0458b5d16b2091c5af41cd8d7a02f405d80b9004202bc00c808b005602243518dbb07be0d0415c83e70e3a15542bb859103ba07f412a81cd0a7207e436c86e50d8915564b586150a3d0f9e05e80b9011a02242c9896b0aa907f60468575011207f42c883e70a3d1bc612d87790d671654057801913c236ea28fc76b094a1d7a12dc25b0ee50b8e05d80bd0ab20b8a245c3050e1a1f2437842e3817600ac108808d166a022c17187810efa277c15642e3965e149459b425b817602e404580890d66096c2bb859911d5096e28f877b04b6122c28c425b8c2a1acc05d802b05c6096a30ac0bd0176185228fc6b3011a02241af85750afe160c28c851f04b72a1405e80bb011a022c2e885b304b61de23bdc71d0ef11cbe0ba81b68d671acc3bc471d817a02e434084cc8d671c742c880bd01761acc30a471d8112022c4e38d61150e1dec38e83230e5d2a1e00c802b03f22cac05d80af04420ae459e43198116022418c47758116022418d822c86330c6411646d9810e022c13587750db208a438e4a85817602e4045808905be23aa32cc5410cb12a0e3388607083524262a0832c900f242440384ad1005242625884b5121111ae018846b14bb0d7c52e8334925b24b42588810920f20fc2568852907312c42568838900b201425584a71005201640284b5120d1446045808d0a21039e13980e7013927c619189f11419271619189c5141916c62d884e695030ee42434a7f81f204a21b2c36505f529f62b3856d0996121253dc4150c55231e0c988c694f306fc26484e29143161c2c589551142044c41345078b12162c2834a77907e04443f34497892e16242c388ad0226215a53ac5890b0e26b224bc5890b0e162c4c743818702125c6c24a4386be23dc19a4553803a154a171c2e304110f6e2a183da9457290c01a4a1d834228aa479c4651439112e02e80d904f2112a119c45d1475027e029809e83630c142178525046623cc0d887ac94e7287c1ba801294e3117432d4a6f8cd629b602c82f2860f0c9c160830690df1504194439b849610241cd46cd90de1b32535c4df01e6138a532ca6516b529a600f807694cf2db45de8175179129965db817517811a8e35180ca90e721cc0a081371811298e5318141026e3012531cb1102722d02530c20f04160b846b2402d805a0e9a04ac0390129188e0ed862294bf3594525430985820c2252ec1a102d12956041808116ed218e0c3886292fb061c4be886390c604924bec13116c123a602681f903e6150c19648899ac616cc2da88e90571221e2e484e6910b134c4be487f83be0a5410448779236013405a8dba8bc703b42f1453b8a7629521cdc8890b2621fc23d85b3110e22141de84e90e020f6c1cd88770a3d296e2c18577090925b623484868fa301ac4b6463d8b1e18f46ae40478332022407987d0802b0dbc023801494b3066c6e9423f9aca083211dc08b052a032a0f3c23f0476079c1534a57832a04b2208c0e9086e104404e801f07b9295627583ae938b271432846638cc60c22529c92510de2832528c5930e6927163208e868d731ae42c9876f0e7e173c257874c8d731dbc25684b10d71232e28a8a02906f04c446547b3938a20da296c5450f650a66296829881c7068c07144ef8a8613ba4f3c5950b92279a487cd4b0025) (ReplayFast.packedGroup 6 0x11e616a8b6288db037406c835996ae1b2c57f40118306067c0088b5282af1aa45b1405b8d9606945ab40118e163912006cb530022016c57f87550019004605980c504120074008812f1b7601ce3aa8afe80230314104801d041e02cc0068077002214541e486bd16e100460628209001a1b2c5ab887f16ba020c0eb8b5903062d9c039822116c22d7c0ab8b6b01be10941d980110cca0a0c69c8b631c8a067c3854157818a082443f81d7018e18040ab835904e614fc2ab4073818a08240f188e5041d016e039805a834b04e45b64073840a01cc5af822116b201340fc84e911d235f4362405b816603143cb820b041e2d6400e8dbb04422d845af82f10bc5003657f80b3018a088c1128b5916c22d7c48d82df16a6003468f8b56801b2bfc06b8b630306031405f80b913b2275c02d8b7108f2088c5ac8b6103ae246c3cc81a505c20b74169850d16ce16140068b6f03422d5438583f90f86184469c8b651b8217a436d806d08da001c24d83b516d610ac387447995fe0cde1128b5e80b7140c57f80d700b62d540d08b6f086a0cdc5b18183018a02fc05c805d13b2275c1118b5916c2075c48d800d0f320b4c17082dd16ce143c2c281070db62d9476587c308f217920d2c0c50a2a1e5a006c0d7030602cc0628431001a09f41418b5f16ba056e12882b680b70cdc57f805b16ce10cc0ad822303ae2d6202dc1a702a606944ec89d70b9203f419b8aff02b610a42178b6b16d21afc1bd8183018a02fc0108aff13b2275c48d82d30f862d9402d8d111446281c287894682b703f40408183018a056a19bcaff050a0a2c13f8b5d16c62d7c35f87b9066e1d92372c0690042032c14885028d7f088c5ac43cd83be01cc43f407b84fa0a2c5af8b7101ea10f476b40738d9603b4147820b00f636ec0a680ed1b760a3c039407b96a603b4147804f16c21b9403980ed00f62dac1e685150d7d1b960278b650d962d5c07682d316da04e4372807b07922d9c1f58d3b07611b9607680728d97026c0758b6102920eac5ac822116be1da41ad82e111120c0235ec55d16d5140e2af8b5e81372d6c2818b710abe2d7c35e809b0dc9140e5ad85030d962d7a362c56316d5140e14980eb0d8a0ae2007c19300be0b540058e1f1c0e395400782008017002400585028e13075416a82011ad61392383cb71019202d42148433086a10bc5b58b6716de2da41df83bd0e0e13c43a484c508b51c1e1de8d4b098a349237fc0b7016602d4057822315fe03bc37086fb8d862daa379c8811d611bc609b8b528ddb2d843f28b588dcb085c5ac46e180ca03b406546df96aa0c0c0b446dd81060a0c70f454d84f60a045af854d16b91b6e1bc86dc8db3087c5af46d581d6087c57f46d388522dc2368cb5904422d7a366c0b700ed1b2e5b083ab04262d62362c35b16c11b0e2b18b5e8d7f15745b846bd82922d8235bc9c300ed1ace10e822316b6246c5ac46a985be2d8234ec4991a951a660c38b528cdf087c5ac465389ca3a74390463391be250c190891c8c2b1854460832711e1185619283231169177e2ef886710da0c9c43e45df90ca21ac19088788b9311f423f8d648aab0c643d787b686330c643d3453998b62c8409d8bf28a3f24c440d8113113d1026503865e8807100c5ef840916d5100e206840316d1146e69c80148a230db436144c18b12090225dc0df08520aea245c6091c56130a1f5c18702550f9e028812087bf016409043618b822542008c6ef098200441da435f86be087410b8b2886bf31b41118b32837f06fc2704349837e138a18cc7a10f450b8e34987d2857b0af4624821d16350af6111821716390ace15e824f05660af41278b2685af05d42e242bd8442088c10b8b308567086c592425b81da013c03b41dd88ba1f020bec17d14cd07363a3875109521d12049c6cd124900860108092823b0e5c3014021839a008423d85ab07ce147a010c0bd0b22073405d80b9011a00ac04480211ac60a9415985ab05ea049c1048d2d0a3500862c881cd01720084357845d13c9008635280af01760ae435281cd003200a408e869d057a008401581dd03e60aac37d41dd810e022c13586d504b6077215ec0b9015e072c04586e517861a6435b81b30d7d00861de80208567164405e80bb011a022c6b185b30ba1096e12582491799073634080938f0200841de8740804f0afc3294021812602ec0578027039a0aac010807d85721bea010c021039a02bc05d82b30446089402e808d010e01f400c808b005602240f9825b18f232046108c7f170a31bc16f842b06e2033c5fc8c7b076a063414185de855716d423d425b817602bc00c802b04b5008601080b9017a02bc05d86a3039a0064015834105561dd412dc2b304b50aae155871d011a02241af84650e390aae046808906c2073401080b9017a02bc05d86a3043a0aac1a0808d0116022415e8c271922323c24a87150e5a0c8437f42bd839a008405c80bd015e02ec351821d055602241a0819700ba0234043807d057a30b46158b75185210b406782831df10af60e680bb01720d04112821d004202f405786a309160ae464c42ab817602e41a0808b0112325464f848b186107366b083eb004202e405e80af017635843518019011600ac044831911d615dc3ed8351039a096e0f9824f843a08941118c6a839b021c00c808b0056)) (q (ReplayFast.packedGroup 6 0x2d9a083c00516ce2d4c07b802f0766199469c820905a61a840ab405b804600a400680cd01b6032c21d8b6a801700145b380f716a6041c52b86111b82002c5ad8195014a016c4858e0680b711b45af828f00b5041e0058b5b05a6001425c811516aa041c01788690419002e5a9800b05aa06945b1400b84362d7c0aa8b53032a029407b805b0016381a0d2c21b16be055400682d305162d820aacb5301ee0a341488b5d16c60b542468a56824b003c5b18b6106a21eea08ac153147a00144b6405b800a2d9c5a980f7004600a400680cd01b6032c5b5843b086e2dbc08a8b68800b2d4c002805b16b62d8416a8b63024a2bfc169800d02aa06945af828b86a20d020d2c12506190556148821916bd016e02d800505a600bc28a83f70349049602d83bd0062006c0aa8077016e34fc234848480e72d4c0118029001a105a02dcb5301ee00c4039833100b62dac1e48aff0eaa049405480a71c8a22041c04125806201cc198805b16d60f2457f8b53004600a4006828b16de065409280cd01b2032c23ccb5f051e155a145c05b16d601cc0028b53004600a4006828b16be105e2ec80f516c63b5c16a8b5a851700c4039833100b62dac1e48aff16a6008c014800d08da04940c3819316ae2d8c39d85d70dca2dc202dc07316a6008c014805b16de0a2c0c3819316ae2d8c3c98b5f0ac2152c5b8428b80e6105c57f875501b62d4c05280f7024a1c6c5b4828b0aad105e2ae8b7106d61b0a02dc0db16a6029407b8195084e049457f805b0d061bba092cb53014a03dc3aa8e4508f21bba039cb53014a03dc2108445087e10e45b78b6916d6065404280db00e61bba082c13716ad01ce5a9805b00e500165a980a501ee00142108445087e10e45b78b6916d6065404280db1c0d001600d84db000a2dac08289a315fd041619b800516d600c426d8331004600a4006812501ea127c13f869f0e0d001626d80a501b604145b7815515fe089424d875516be183c69c84170bba17a45ad806d000a0802082c0db0062136c198846916a6029407b89d913ae06542138e070102002c5aa8b5b020a0ac226dc4db15fe14145ad8417066d0e061e287551d962d92145c02f13b2275c214842716e22dbc391828b058e1a741c08108882f00bc0068125051e105a282c4db09cb087457f44db87922dac2b18b5f024a0dac369449b96a603dc3aa8128824b2d4c07b8125051e0a441468b5b16c62d74350848d9ad61d6a092cb53014a03dc0118029001a032c37080cd01e22bfc5ab8137030e049445e84799a720004282441787962dc428a820a87d70a7428a821105a613921f4c00d043608745af86e115fd0c3610c8afe8563143c28b8584851700bc391852913f50296052830d02ae0b1c15889d913ae0a2c1418b7116ba14ac4a3430d814a09dc01782088563029413b802f041202941588b710516055a158c0a504ee03dc017830d088e11242218b6716de2da4158833904210ac6186844716ce110c5b4837108922dbc05280ab01ee00c400d8023005227644eb83b50cc2379c1f4830305961d8c158810716a90fa6186844316d211245b7844716ce09dc07b802f001a090c5ae828316c60d0c19cc2d3022a2d4a186c0a504ee008c014802f001a032c186824316ba0a0c5b186ff0dd90c36014827700460294018801b005e27644eb82cb08d2082c158c50d14690a262fa823d04a902965ad828116ba0a1c5b180a5061a00c4014802300360b2c49b40a596b609ec5af800d005209dc052828716c6008c065828116ba0a245b8802f13b2275c12183e90a560ac44fd8338814b008c5ad83eb16d609ec5af828716c60a245b880a504ee03dc006844916de105c1a18a59067e0b4c5ab834506a2135c4be8b52882f0a245b8844316d2111c5b3837108922dbc1408b5d050e2d8c05580f706060c345aa876311ba185a1f5c28916e2003421e854c879710a4219842f16d62d9c5b4808d093d001e0c98137000e1bcc1d8c0db00d9001e0c9805f01b600040038003007a04945ac86111c261e646e0849b16ce14545b8838588520a2c70f436b888e003414980210dc10d660768d7684ff0a4c44741f784362d7a0a0c0d7028201b20d0c2851441067e077843b00ca003401080cb0342069414e819e834b2d7c2af8b70834310ec077800d00423b5c0cfc09b16b505560aa837b16d20dcc5b2836b033e2dac201842316d6036c3658b5716da136c22786730cba0e145ac81f70d85067e0aa80ef14d105562228a1101362d6c28a8b710aba05545b5419d801a09dc13f819c82ab008400680ef02aa3b5c368419d8dc22d7a04dc21704362d640fb8b5e8023183c5ae85dd0eb500365b6800d16b600445b5809b084e2dbc0d18b6316a60b540ce8b5703421c2c06d84db02720ec4431409b80222dac06d818301362d5c1ac8b63033e068c5a9870b16de135c0d28b6d0a9e39143088417096a12321acc35916a50ec605980c5068a0d1c15c8b5e86b300345ad801116d6036c143800e813700445b580db001a2d6c0c1809b0332066c57f8b5316aa1c2c5b18081050e0b543aa88bc81b7036c06f8358802300345ad80b30bca2bfc3658b57042e2d640aa8b6d07622d4c3328d39027200345ad83eb002211e21d8c5e515fe0f241e58b6707622d92386c21b16b5180610c8b5a8bcb00342abc21d16b5) (ReplayFast.packedGroup 6 0x40e081899e826b131c2708439091104ce0288922825b0394092c0510139045629e88b6820f013403c41059896322426a8c8681b7165415240ad8b6a29e2054c057009a053a053c2dd040a1f9453989470db50296018801f0235028e0518835021a228a051c10f02221f7a04dc08d00ce0a744df407b8c7e1e72036c08d08821d9a031c0630492092c63e840d1905018e031824d19521034655406398e6103463a4061826601845d7813f1625018609d81351615016e4398538807f150c189403b8aea191a006c229060d002e1f985fa8013241c25a84b11315001e35c8a1a800b0a7c3c640038632155419283270f510006000806115fe000c5ad827b050e0a0410a8b5f16c62d745ac8b6106a200fa001c00516ae00040558003015e018457f800d00122d8c13e807b16be2dac003803a800b000c0788b5f000209f45b1827b16b61b543764001800a000400180b7016a02bc07a8b6b00160fa45ad4005800200140fb8b5a800b000c0308aff00c62d64002800b80162d9c0308aff084e10a45b78b710a2a016a005cb5300060184212843308622dac39d8b7100162dba031c1d7000602d40308aff04160cdc00180b5001a03d41e58b6b16e2109428a8b66800300040318b5b00131aa40308aff1b121afa000c06115fe155c0048b5f00022d8c01dc06115fe1ee45ac803d00062d4c0788b57026e03d45b58193019a017443f8b5d0dba179c1d840098002018457f821f043200245ac81d716b5003e05a82088013000c05a806115fe08641048b5a80032d8c031800116b500165b580f50db10006002800900020b4c5a98193000603340308aff00762d7c0788b57026e1e94036400585a62d4c0c98003019a018457f805d1c3e384c002800f066d00165a98003019a018457f805d000a00345b5873b01ea2d5c5af83f90dbe0caa007c00300c22bfc078800e807f094415a4003800600ee030822515fd004601080ca8007000c5af400f800e2d5a001c00300c2003c57f40038042018457f8005001a27644eb8003043a088c0088b5b16b22d8476b828f0f72075c17087e508420b7401d86db16ca026c5b3803f0de234845ab409b96ca2d8c5b88445087e10e41dd8b6f0832100c1b040739aca082a001c021001a0a4c00180ca8023018457f821d04462d6c3cc8b5880070034010801116d6018457f844316d2111c5b38e531b8217ac2248b6f01b60a4c0318b5b000601b45a98b611a420412001c06115fe000c01e8b5906721ee2031c4e500c3028c030807316bd0186051806116e20084032800d0ac62dac21e806280e7026c5b3806116e200843658b5700ca0034008829300e60ae45b580cb16d20d1406d842508920dc45b783b50316135c3328e1b080a19cc0dd844f025e1d740278dba814703b407786fa813701845b8836b16be026c07786c4813701845b8836b16be111c0108065001a018e065829d0e1901862ae8b6b00c22d9c2198d7d16ca0db41da86670bba018c5ad809b0abe2d7c5b08b5305aa2d8c1488358813703bc3ad821b042e2d745af8b59051a056a031c0a30d0601845b384330aba2dac6be8b6506da0ed46e080630d962d5c3e38b5d050a1a64197846d16be1e6404d40a380c2151c0108065000a1474051804d03ae00d427988e48147151c030851d01360f34281409b8aba2dac6be8b5900c22d9c2198b6506da0ed43308e2b01de00840068b5d0da2074c76b828f086e2da415b82450341018603084390d7901860108065000a01845af821b04422d6c5ac804d03ae00d41b9837f11d10186010819d0d962d5c032800d01da1a7c3708ed716ba0a445ad808303aa2d8c030809b16a606241e482d516d6080406d8e55070901ce22182930dc1016e0068445066e0a3c3ab891501e22d5c07a8b6b000f2d8416982df16a6001c5b1403b8eaa2d4c010846d16be036c5b5800d00d600ec24f8b67014e028c1d986651a7204ac16986b280772bfc2368478802303d413f400b95fe002c007c00f16be019c5ad8b61018202c44eb821516b20adc131835c80170084006800b05260ffa007c0670c01002e5ab8aff16be04dc05380a904322d6c0078b63068e00ec169800b099e218c0dd8b6d000618842f3814080170b4c5ab834715fe002c0548421001a27644eb84cd0022166c24784650e162d547588d650c12183c6f380ad02ca0fec1818b5d048614ac3a782dd16c100ee57f800b123619ba008c9d913ae00ea007cb5715fe08645ad800b13b2275c008800f00771f8c5b4842b16ce14542e4820a801f0034005870b16aa003c18186a906850046210800d08a2152c28a851316ce10ac5b488f3090d003e05488ff091e238424e400b853a1802002c00d0052008c018800516ce04545aa800b084210cc218842b084a2dc45b78b6916d612641ee87e308a2114c14e829316b62d7c0cf830c8017002c5b7800f00b604545aa800516ce2d4c05280f70036008c014800d00222d7c01d8b6b00e62d5c0c3817b15fe1b8407684411b762da409780850ddd01ce007800b16de00445af8b53020e2d6c02d80a502490046083870c801f041c5ad8b53014a00440078b63052207da008c0c9020e2d6c0058b6f16a603dc05180db08da2dac5af8073051a0044096410796a6017c083828f16be11b4052829516ba020c14d8b630326387c70d80050766)))) (q (q (q (ReplayFast.packedGroup 6 0x36ac08f831d0b7634340be808708220974133826501d201ec0658277021e0a74156815b17922ef45ec8bb317d22f3c5f08bd300be074c0d8415b826205cc62f8c6518a231a4182852506d61eb2098cc1d17de310461b8c4702622702087c10f02b6309461b8213185d056e0b98c4d18ae084c627410f979e2f541098bd080f7047c03280670d2e056a001c11f065e0664023831b063a16d40bb84df09c60a1c0a080c70336043c0c180810006302c3e6805f01fa09bc208825d04ce0b8469c8ce3196a321c67081d30029000e18e831b065e05dc2da84df09c6050414380c70336011c0cc810f030634b452d8489023e16ec00182d30b360bbc0b2829919fa2f9c0bc8ba10822097467b82a71976149403d4299808e17045f48c1702f203e453f8ba30c12104412e8de719f232f418287628307296c2448c45187617040018c470b360bbc0b2c5150ab1043e2da84e3050e066c0d3811f02ca311461d8bbd0b7e1704086810f06d627c444d41658b6a138c1438a5b0912066c0c184df023e16ec0b2815901462f645f38323064e0c142e088bf17a62fa42cd82ef03be232a0b2c36b17b22ecc14c80fd11da059419282ec86d70434087889685332f9c5d985c1092a2fa45f082991a36352c1f8841117a6114c54182830a2a1c245e843698b7216bc215842f18c631a42858d10865f011c0cc85b5065d0d762118098865f12ac23d89a48333066434087e6850f29ac0e284e28333011c0cc866b06d106662da836b09920c7418d85af0b72066450481c509ce0cfc14880c101760cec2cd8657023e029422e82f30606281c170858504d613f425041998636011c1b584c91b5612e42da831d065e0a1c267819909ce0da422e82f3060619ac09e810b1186046c014810106ba3a2431a86370d1a38ec32883850d02206a1c2c323124a28bc5068b470bf2302a1aec7fd070a317c60e835d17e90e161c28b47026e302a1c2c347064a298c3f583ff0b360a3c17741998636011c1b584c9097216d42d785b9063a0cbc2dd81a709ba23540788385100a066450683230c9e3394662868d0ac2171a1c2c66b0216069c2da847b1016009c40d436b8b6a011c26f832b06d31a040d2435d864a194a197c47b10c10cae22e8d1305e50a1e3408794834b2124253883e833f12ac4c141999026129c40841778b7216bc2da85bb14d6138c0cc88d4808f0c7418d82ab02ee011c2da819f126212d440d41a1834229dc087810d114d06863de879502261e7a023c5b5063605dc0cf817f098a184c15584650b760cac24284df09c61cf46968489137216342cb8047034e08d41d7854707f627c4490419f850e19aa0bbc31d06360aac0bb859b0842101424788f5034222ac48c894111b622cc0cf84b90c9219ac0a9810b0cc506864e489cb091e12c41ae81a1101505de0bb82ab080905de232840306d21fdc155831d063610844e68177034a0cba1aec80b0fce067c3fc41a588ca12c440581a50fcd0cbe336810b065e12e424788ab1232214c0cf88db06ba0ec43e2435d8cda1194179805906ea291c2dc8a270b5e16d41ae836b09f2173c1c241778fee119421085af0b720c6c155836909720fe417983750cda042c191848f0b6a25dc2e7841302ee12c43f382bf033e18ec3fc836b0f2905de4558853004e05dc0c08b7c88430aac0044417854609aa202c861096226aa201c31b080623dc155866d0011100e232848487f7218425a899487f32464258880a87ef195c13543f3855e25221f7c32306421fea1f4c4b5095a1f821e6c7dd096222921e5c3cb18aa157c63343cb8ac6157462c43bb8b0207da1b8c46506e10ed61da8841096226321dac4b5095a21521d9c92d096a12b440a43b18352009a1c2c59b1372121a1c0c5b90b5e0ac4177437f909a12d44c2437d82261ec2088c37d100604443c7437d822604343d54371868a0cd20cfc3210582067c492432b8656184c26284df08a60d121b5c4650cd60d741198a43051a19c21b0c593090d0d762328a470cd60a1c08c83598d7222621a2c46509050ce62bb848685b70b6c19d43378c2a18ca197c6b901850a1e0bf84c50b41046608b8119006903ce0c28286800b03cc002409f9212027a0eec58b03b90cae1f7846a8633020c225415f831e057a06dc2f501b50c5e07686b682db37940b64313819e17f2186c29114b108ee033823a80ff01fc52a430388ba29ba170c0e914f50b260ef82c882e316a40b842d58b4e1d3a146c2c509e90a2e22e833502d5015e02b8d5e850f03443974281851e1e0a106c20d04160b4c13b88bc84930b74170837c812b092404a427f8aea240a107c29b041d09a61b98dd8813f0c5c1968269013d098e08c839905cd09461c482f2800b10f4002420188ba0804179424d94d6115c26f424b89ce35f40a54229934a0564430422399622e641248cc2844315244d7421b8b2e121a10bc45f098a184c1ba84828403344c26f41f785d20bac14d807283ab0dcc24341b589621f3a005c00b0afe19a20d2c38302161364013419f8c7a1a4434a86370c8211dc0cf8e88834312e4268864902a627120cfca0d0a6e06d20cec9310f62065617a8d26831711ec17d417b826e04e4581415d872a21ba0adcbd5161e055e10c8bd082ab023c12486ba828302d4306413f805e00cc4e98659075104ee0ea815d0985) (ReplayFast.packedGroup 6 0xdbc1f2409b99762ff4035c191014500e600185b5002a138c09784cf008e091401c841104ba099c035818f0102033404d8cbb01462ff2066cc8d17f6028e24a842d0bfe09ba04dc12f03a6130c3168e13043e09bc04ccb1502923022040ccb91916304c0e9848b04dd01ae6748ce30322125421684bf0cf2384c1378c0a8073000c2da801506921cf4535812f099e011c01c8ce90322302c2448d2d04de01743088ce308ea00f624a842d097d00e600185b5002a0d242718a6b025e00e4069803d00d6302413e88af085a337a035c03d0b6a000c00a83490e7a29ac02384891a5a337402ec5b50b7601aa01ec0d304fa063c15180030b6a00541a4873d09c629ac09784cf008e16ec0a28149091234b421c803d00ba0104512806b911a0dec68d8d4b124e08d41d785510c0d01765a88219194500f6069827d031e0a8c11d826b03ae232c389803d00822f9c65d817902bd01060408495085a0744457805d162900f6609859f115d00e613e812f17422e5c0a48b7316060364457842d086a08645ce8ba301362e3200ac039002a2e5c00184dd002a16d40208150802b00e426e8015007a2e0c1338265189a087c62b403d899e000c2648039002a04bc18d831d048a061406b803d16e609bc3048e131c5618840dd806b172a094c12f8b931716074c10a84c3171a2e6c147833e80d7087c1a38b8b17361f9410c8b8c807b1374001801500d6133c26484c70296017403d812f008e021c208825d04ce09941f382e101d2008c07b80cb0146026401e829b049d00f602e80811816338c65a8c8719c209bc1b781d3007a1592051c081195a32146668ccb180a074c28d826e8133035c0c283470376087c3108bfb1c2609ba047c3ef0132207200ac03909ba000c09784cf002a03340478d3904de028a066c00309ba00e409786211c2609bc2da8b1500822dca047c4cf0006137401c8015025e023c051cbf5030a05cc0db80dd16e60994602408f8c5e042c01c84dd0992000c09784cf0b6a06340a5808f0082054c18d831d048a2e0c0be81b701ba2e541298b9309861ed45cd408f831a042c0a9812f099e023c5c1817d036e03745ca825304be2e4c0e98b8a811f042c0a585b50083187c42e869a802b04bc02380cd04de384c69c8621002a01040a38b0304ba099c59c81d316590106000825d04ce2f4c0e98bce802b0104066818d01fa017c040812f002a051c5e4808f01ba06da00acb030822099c1708b4d165a00545a5408f8102054c0be841104ce0b845f08bcf002a2f6a020c041028e00041328bd480832c0c1328b4080731374001812f099e0914051808f02ea061407985c50c42010401c8e1304de03365d981471629023e26e812f17ea09bc3048d391bce18142f4808f028e0c4c591408f97ea063407e808f02a604bc0be8bc902c2129c07d40a3825e028a055c59b1b4e102203dc00306360c7412286030b6a080426e866b11ee0c0c267807b028e30e430184cf060619ac2da820109ba01ec0a382e1172e16d433581470402137409784cf014730241378e130c4203cc62d4099864e1fb203dc2e108ba16e42d78151013201ec08b845d00d211fc68883730146054408b812f05b6033408c8d6503ca02aa066c02b01160b3416e80ab81562dcc5cd8b9302762e32055c11101562c545fa803905ad02ae1378e130c4203cc62f8c510276313a04cc15111ee117404c847f06e601a401081170b7216bc08c805714bd028e01089ea8133117403dc36104660bea001c04706360c742dc85af0b6a09140cc8003060619ac301811b118602940178029020203fc03d8bef01320b840518b7d0302307204cc05f0c060c0c22e84df09ce310c26484c702821bdc322833f0f0603340758b7d187630dc58c827d032600e40878c410be610042e7809901aa10946238c3f0a160cc203dc31d048a011c0cc80030cd6230c03d81410b6a0c0c08d80a309be131c264864506360cfc01780a500521bdc07587830202180c22e84cf08f602ac078813d0be6173c4e7896081e31564086821a815703342d785bb07aa02ac36785d10ab214ac0ee40ab81562e7c2b18b94815703c405585ed02ae101c33a849282af339413e8cd0827b333467c856119e503c60788111831e0634605410d8b7216bc285855881e303c45a78563168103c602e8039021e089466840a39a1a0caa03dc66b0606046c08080f70052180c22e85b90b5e16d427184e70992341c09e82e100f611fc68889f70a1613a4134840108a209dc0518bf518ca2c8c5c1805f031a0da435a40a3810205d40c28b73173a2e8c581817b085e035c377407b8c06139c170845d06c2224c2cd82fd0fe1000e18d8047000613246d5811f03320c742da85bb00f60cec504833f0cae0a4416981c504ee0a7c273817d08220ab40788111026205640b980a30f7e3144634852518c903c65e48bbd17662f545f48be10102061407e80dd085e381a03dc31b008e000c2648dab098e047c1978199063a16e42d785b50b76091403d84e711aa033407580e501e21f340868bd5161e056c0ab410d82220c8c0b2810d06f90596255889c82230dac088879a82b716e42d78bbd17662f545f18b0f0002063c02f827d0072043c5f0815b01aa02642498be9084a17c45ee8e130b920faa0adc401081a17cc5ed410f880e0d7203dc31b008e)) (q (ReplayFast.packedGroup 6 0x1ea038c04700be16d40ca8055003e138c0d3807100f7009c035407180f61fa4157834c80bf015400f80470d02017c038886100f712d40cf4071808e007c02a868100be068402a801f008e1a0402f806b00e21ef425a879480e3009c0d481a480bf166c22e866b0216121425c805f064601ac036ce890c6a18dc34686510b8e157c347406b8fce12ac454405f90c212ac4d2405d80ba12d4253884a80bb260c255884080ab1a04023831b122612ac40540498b0224fa021c14d02a2012c09040418cbe266c14d833e803f0c740238681003d00fe5088520807319340f88328803f206c2558938800b02ec181866b0c0608cc0a2837300b9000e18e831b008e000c05680050b6a137c27384c70072065401e801f025e01ac4f9819c807b166c03380690182121c19f88cc803f000c05685b5000a137c27384c7038200e4023806b0b76007c32280cb00da106c0e6401f8072000c01e801f0b6a00142738149015a137c26381c1063a0c6c023806b008606542dd803f08fa0154020825304ba195c11a807107da0122020c003015a00142da84df098e139c0e08039032a00f418e831b008e01ac021801f029200fc23e80550b760104132830d052614042c0871308361152020c5b509ce05240568dab00be1424038807b00820c1459c8219192501060208b1880f730dc1828cac80e333145a382191939017e2da84df09ce05240ca81a709720a8418f834b0c9e1a3402f8b41043a326a02fc3f30abe171a02ac0bb008e0c6c6d585b90b5e0b7410182490562042419889ad07160f4a024c3230c5100fe05d8039000616d40ca859b000a139c0e084df098e02b42dc85af0a42121c4fd858308ce0124280823b04060a3c103803f0069012600180390b36121c23385b90b5e14844fd80bb0b6a00142738195015a0c6c18e830d0cae0a6c14f8523007e00d430c81ef135900fe024826b00aa00fc4d6404983e226b200fc003015a16d400284df09ce131c0e0803900d6010c2cd814f0022007c2438a3f053609fa00fc049003e0edc03b404986360c7402f80a900e20124508820705ca0c341fb401183820042035c59b03820c0c3358603113208cc0a2837300be004201ec003007216d40ca800509ce070426f84c7015a0c6c18e803d028a25d402183030c0608cc1b9805f0e4e032a02fc0bb00bb281c0554043863a0c6c0a2897500860c3419f86570536266c16383e70fae09aa021c1450b7216bc51b82e513f608ec09083e70fae0064140826a807b011c18d866b100900e600180050636011c18e82450d0216d4056833b09ce069c26f84b91b5600e443d803d116212ac3f5403d812624a201cc1a7007200f41908c3b14a608a201ec039007a236425587fa807b0c8c3fc88d702b230ea01cc8c500720514335803d064e147c5ec403d9276129c499403998723364047832702b224ea00ac08f0ba9001618d8047000602b46d5800518720054129831b008e000c0568dab04ca01fc0028c3501ea097c18e8245007a0b4c021830d0071010e5f78b7d184a010c0e9812f099e307409a87b5030e17140688c3b025605f41418609028e0aec71585ef1632292c11784931dae0f640468c40807b0c6c0238003015a36ac002801504ca2df412f8c25008603d409784cf063a16d4122833b187600e42718c1d098e06242e2817d028e292c033828f0d4500e600280030636011c0568dab002a094c61a8c3b0506099403f8b7d01ea04bc18e85db028a052439e8c45177a2fbc2448d2d032e2c64463805f00ba033c70980391881005618d8047000602b46d58005002a2fbc2da82d3186e04bc26785b90b5e091461c807b007a020458c80d9043e30942ad825900d62df461a8193025618242f78493096e0252035c06b187102060978149028e30745de80dd01f2218a03dc27d04f630ec16f8c2e807b0c6c0238003015a36ac002801517de0b4c2da8245007a2c640a4814709c630745098bbd012230ec5be841101c604c201ec31b008e000c0568dab000a005461b80d9007a01ae61d82df00830864617403d8636011c00180ad1b56001400a8bef00be166c169812f063a0c7c0c98a13025607042ed8e130e7a31142448a5b1a5a10e4177805d0476310461a842d0db90056001831b008e02b46d58005002a30e201cc42d1c3d005618e85b5031500160358005000616d400a83490e7a29ac09784cf008e0c7412284891a5a10e402e803904a6099412f82b904ee010401e83c91afa187412640418102338a01ec153032e026c06681d3007a09bc60a8b73162a033c020403d8c1218447158475098600f4674406b800a000c2da801506921cf4535812f099e011c18e84891a5a0174305803999a633340358c04800b000c2da801506921cf42718a6b00f604bc267804706360c7401c84891a5a001421c805d18261c0c1378cb90c1e177419d82d3067e0a6c3ad8ca0800b1cf4097848908721c0c04d8005182a0644216803d081e0c6404c4005825e1cf424484390e06026c13c85bb1a5a0f541b38047048a063413786090c2234e47158475007a028c002831916a2052466f4005885e0f8467e8231000a056436340a384de18246f3818d01fa0584051842f19fa001400c80290ea21b9c090811317cd028e137860913da34e40c68279115e0c640698b511742187c170840119de) (ReplayFast.packedGroup 6 0x297419a8a1d123d013e21f8a7d04750056287851504560ebc52e89b9068a1314692841e801f1a6c0a481470a2e145401c804500ca01dc05780b5016602dc07780ed002a00bc234800f1bee12145038a1f0702042415885b70b6209d420f84cd0fc6059c0f3804e802b01140a38077061e03bc07680b3016a02bc34d81490a2e00e4032803503c2077c00a848500c6169c26282b10b6e107c414406384d6143c28a87130832018c02782b080c7174c009404f892e01365028a150002283c1cd89fc802b077c10281e1061e143c28b851513b615b4232847d0e2607fc00a88eb0591005620c84e104d60d0c02382f7009e013400a83370d25013e1358a2902fa023c3e9401584d6207c3ea801500c62e22026c5df09a60b8a023c41909c2259c483869311920c9c48084a91225011601c804f078e0dcc022807700f202dc0a3804d066101161e3804f06e600e40328045062e020c03881cf14220cc468586710a6202f406480c7042200bc0f081e3027e0a2c154845d090a23ac2c982890cd6050c09a8047073a2582023c5530c3e13bc0428891008e088a042c0a1110a258c2ef81550d76091c5c3407181060f1c0228317009e00e403286cd06e6012428b85150a0e11740268117010a359403840858ba629ca041c3c714990136335804987520e942a088b8808b013c1e3807706e60f1c2cd804f0a0e019405780b7140e0cc417482050a1e011201cc065009a075c260803900ee003c05780b5016e1e5c2cc80490a1e028c1b98a07014e03346c084088093075c0268039001e01dc05784c100ca027a022cd81019900e601c809b028e02540eb80a9121a285c0654039810a075c0548a030f8e2434026820b016a36ec0fc853b025e02ec1698a1711c6026404a84c100ca07cc2a1809f0792036c06588e900720eac0248d2d01ee1a74094860907fa011c0228563199231646578ccf0326037c0418423041901166768be519ea0114238836f070d027e2cd809e810b075c054820b0176243402684c100ca166c042809f890e14842bd85830199021604f80a9121a01340eb820b016a36ec0fc81f30a86280c3e3853b025e09dc05d82d3142e238c04c809500ca0f2406588e900720eac0248d2d0d3a02142af8cd10976315a04fc0a903ae280c4718cd5013e0f242b18cfa813f075c05488e30f8e013410580b51b7607e40f98543000609c40978099012a033c290809e819f280c50b87c719f633546758be9197a33c421280e1032603e4041820c819b278c5154099813602540eb80a9121a285c04c81470195026604d80a9121a036c0eb8a1711c6025406583ab05e2251404c8bad17620d1c5d34099812a02a40eb88e30136243450b80cb05e223a42bf82e714060eac066855f180a2ffc2388045019e300404c836d0cc20ff41c340cf8792157460140cd982e30445fb8c0f180e2ed41a38471125d032e51b88e8815b046417340ab84c2119c4c940a9812a075c051c04d03f213a4474409b809a36ec05a8797012a075c04d850d11d1026e04d8877009a36ec05a80a30f2d026e0268dbb016a1e5c04a81d70a1e23a204ccc07180214445ff4095813201346dd80b5012a1e5a04cc021009a13040eb8065013624341058a1701b603244d68a730131026e026809583ae0194010809b078e028c04a838b0a1a13044fd857b0435028e0eb85a303f1026e1e381d700ca026a042c083010a32e204dc4630435026627e89fe812b0134120405380a607e2049c53f09f208e41d7409182d60952047c7d5020a005600a808f1019020627b84f9023100fe01f8d2c801f003c03b407f80ca006c03780cb040e0a6c11682cc80f7253425b882480d726ec25a84b31065017e19d82cb0cf5011e11089b08007011c00182ab133100b622e82f3046600b45384055894a2082021c14d008600bc234810104c22862020c8230956255a016c3731421007e22e866b046604641b982f2802300640164003808e007c340805f00aa0044001402788860f72008c10b0cd616d40358011132a044c4304011834204bc00889c501260104248884880230c8416084cf034e138c25c892510e218f434880dd030e20dc3208e130612188402081b68007017c00f805506420b0418d800300221a04023806b05a218d431b868d0c7238ec3288d0106120c2c114858f004e22ec49282d90d1e10d4142813911a1017e00880470d021fe425588d6807b021c13540118b3616d402f80ad007a180c44c82010466131c03d8d1109ce0014008407b80be00f4119860306e619ac08b859b11320c0c22e85b90b5e0a34038c021006901766be81508083056402e403d80be16d40ca803d008e0104255805c80db0cfc520405d9302044c45440418b6a06540d2403d808e017418e831b00be02b4038803d0b6a065425c8055003e01ec0108041058e01b2020c047003e01542da805f032a01c425c831d063602b401e807b008201b62da85bb00fe092c03688ad007300e4196406d864601b203fc3230b761f5c1f383df065222b415f82d10c6a18dc71d86510b3a1a3c1138416808316d40568041098e36ac2cd85b90b5e00c423489fb090e04240408a110a1e0e043da807e81030654040407f828e166c243819500fe0cc4040c85d08a901fe27486230565010602182c7008101ee02a801f00be16d40ca8047034e))) (q (q (ReplayFast.packedGroup 6 0x25405040bd89d60452025c38f07420132021c0430096035a044c9990cfa25da036c9e7017a02ec05c808d011206542d585b5024e0b0c03640ef81de222c25a87d2820b0b1c17540f784e209d40ec810081cb079407340d381ca034a077c4ad036901762d2805c810f022c043827081b3119c01240578b9e00b201ec08b0079008e01180d08067015c019892a80a3014406c405d89e20182025c05d0c05010e0e18043009502a601880a8807700ec00a40358b4e16946a58a390026111447e85ab0b5e16a41488a3306a2008401a409d813a0bba04ac5890b4e1abc22f8655051a0252028c05101ed020622e808081a703bc06940c38afe15e41dd404385e2070c02140a188ba0e440504099818619b432a83750131012e02580d6820711742cd89e4814b19ac22e80a50141040619981fa81fb0ddc0ea40f781ce049405a8242802f169400b404f8116021c05780bb10b100e602780f70072139a07dc1db09f503e607c8849095220ca07cc4b7095625ca07bc04f083503d642d84b712f503ce096813309cd01a60348484816f02d405b855881cf039c13640f1898a0dc2077c4ab096225ba003c4f7000e34dc2ac40ed80620ea2003c3af055a023400340eb80b20ea2062c0b5018a071a064c0c91c6d03a650b82ea81cb12bc25484b71085019e36b806700c1038e045808704e503862e782170c05037e11b805a81bb13a40ee40d984e626a413a40d381a620aa04dc09b035e06ac49e403f89d200fa042c6af0109031e26481be815b13b4056405b9312016a04dc8170f2206cc426409981320f3c0638123013502fe2c2837908e6293a059c0bf096e02ca06bc5cd1b49035606a84ad096a213a06ac987096220ea069c4a5105903461c1825100dd02c605888cf09621fba067c83906fd03362628200813f027c13640cb81ca09c2061c0990cd901962c58064818301bc33540bf908a12a441740b3895625c2058c4b50fe502b61c7890881570fa41e640a988d2028204ac391012902460118090806b0d8c271803509cd000627e8000814f0d3c1aa409589d20e8c04a40a38b12169427589fa8143166c522409f937a09c201fc4ed007d02761478a60810b19b40428654813723e42208098809705340a8804b1345026622f8a42812f025c0b640958b16008c030409180de0e0a029c26d00a609c2047c303074e180a042c38900dd019622e80648107020c25b84b11295020e41184af103d000600080cc81030004056407f800202aa038c0010101007e000801e800b000400240578002015a037c0010231017e000805e80d300040814067800223ba032c00113d5018e00086da80c300044fc405b800226ca027c00108a101360008a06808f0004165404580021c5a01cc0010c8900d600085d8804b000401a40238002118200cc5450d0d005e2c2800782c600060008681000d000639f80070d9200e4382804d008e006417880610d4e011c026801905e2013c00b8023023601940128001008a2ea4584835b026e2efa012c66b0d59000600b801905e2008c08d833d0162019c0328001013a151438889b7042a2802000c019004602fc033806500c614fc00081690d16095c1594001802e0064178802302360004060806700ca00944b4824300b609aa031c019063a0cf4033871104ea15bc2b3885e80b70d6c02d406180320cf422c405b94ca08540fe404d809a013e0238025002e189c00c833d089a07e2026c06500ce0d7a023c06700ca030405882b70a660aca022c06700ca2f2c5848219179900e601c82d30032173417f81c310ba1d3425b86c8807300e4355801700ca0184011811b0073006403281c302a100660228019007221d418040458d0200e418080188073006401c82f50efe00e42cc8831003200e417a87768073011437a80390e7a12e44fa8742808b01340f58047008a00e402782af0dc615f43ac404f809e1ffc026404f80d201941e8404d818202c415c806700ca0aca023c045008e11bc01c80bf0162019401180170242052c0d381cb13de1b0437482af1269011e17d8018808b1ac402280690912131425586fc808b1dbc1ac86f88033128c02386ab00ca054400c84a30dd6069c0858039008a1e242f08704808f019402d80bf016214d2022c067146225d201cc0390e7a294406140398d021cd200cc065029d00561cb8d630b6619fa007c00f007201144ed83e312c1003e28785170a2a00e402289db028e052434d800f003a006c0378df7002a160c00c887f04120314064830f08ca11f438980911ae2011c17d86810f65011e33b804708b61734271401985ea00e402289db12c10056007801b003a0054026801911ce21fc16e82b0809b145c2dd85b50b5e358c15882dd059a16f417d4019802a003c00e8df70292145c00c85ad0b660ac46b182dd062e0d9200cc015001e007400c850f0a2a0ebc026843f1a96365c24182b109961a7403f404d8d360054007801d1bee006c0a38517008a004c158848505ba082406282e7009a08b40b584c5083a20a2026c2dd05990056007801d1bee01bc00d80190d36051c28785150072011403285b70b7200540278273075e1c4c42888a10099013e34d85b90ade16dc007801d1bee006c28a887f05e2013c1d6823d062218944698482809f16e42db80390bc609d200ac56f0b7216dc00a8295009e) (ReplayFast.packedGroup 6 0x1174131826913720e2400280010006162c3ec8011005e0434145864b00be035c069401188ba0342006c3c7077a00040068011005602ec01e821106820d441af40118002173c1dc800d001e117413180230b9e117413180030712011c017823701ce0c542d9816b08f603344bb400f9b161a24315804504d500362e7839708ba098c13489b90017031c0d1864b01a5001600085a90b4a173c2d386030786004c19d86a508ba35d4006400188ba0bcc22e800112fe001400e866a800b00040148017000611741198a71088a002c01683bf001e16b42d585a7006a287c47e8d9705e6021c6f281a3011e00e420a800509cd003e11983bf0b3611742c581db101224440318080801729c41198445000200a400b800b0b3611742c585cf04c20edc07d85ab0b4e00d450f803307050006014802708ba180c0068001004a00a42a98011003d00060128233002e166c22e85cf0a8a180c1c18057073e0e340008147001e0baa000c00301c600a400b859b08ba121c32d83730972111450883a7000216ac2d38035143e1204136829711fa068c01c400188ba162c00080668063016400e401b80360142014c029023a01dc2d385ab0016117433582f307220f0c009803114760f0432d8035006723f40798de48063117425e8a3a8053180c00b845d00860282013c6a5002e166c22e858b004a065403682f505d616ac6b2801e804b19ac22e8a6f0c060076000811a8037007407240178c060c0c16382c50006005c335811b003e02bc05d803300f9005e2cd845d06060b14163801703aa009200bc6af0172040a005c00b058a0b1c1818017011a00941bd8232802f002c2c082c5058e0c0c29f845d06ce022c012860306e628ea00ac3af004e0d9a005c66b002a166c2d2875309d614fc001845d0b16002c0718a6d002d0056301800188d2000400a826100361a0408f811d1359006e00d80150002047c1c9839701361a944bb401b802a166c4b683c7078a00a400d802f018611a41308485000203fc08f858b072e00fc018803713f6166c4b684690092012a01bc037017a05ba025c2c7005e15e46aa80ad00960bbc4658073018a0f2a025c5790346029c2938126809311a4018801b005200d44fd804d06a2027201fc58b0052006c2cd802f018611a413082c7039205bc4fd810b007e068c055847b0b6a152c09383cb0a5e351c3da403f8b1607240b789fb0b3611a4130802f12da0b1c177809d11960f2a00ac01508d20b1c00d8029005e166c4b680690152141c01f8035009100fe00a80a90b3600c4014801b005e01a44b684450a0e012c000811f08d20174163803f0202244431884ff073a025406e8003019603dc47e85ab05c2139a025c469058e00c42cd8a1f0093010c311403f800200542cd896d0152006c283811f08d2012403a803f00522444030830080930054000811f0092006c014803108d2166c4b685070152017416389b9074e037408380968093006c017839d03f1005600084690062006c014802f0b3601e400a80eb0b1625b403480a500ba111402485a90b5a16bc01a8a1f1b2e07ec02981708093006c03c858b0b3625b40528029005e01a423482c705620bbc0d1804905220aca024c59b058e162c4b68469014a0ac4177801b00f200fc01482b30bee127c1a88301110e026c15e403f88d20b1c08280370561005605185890002006c03c82c7005200bc2cd811f073a25b4034803f137202fc1ed803502e100060188029005e01bc00a8d4f01da012400d8029005e000403b8630802b11a4163801b005200bc2cd8485150225b41e280150096041428089110c4e051427f84fd016a0b5468b88fc809700a4017801b00fe0b1c0258a1713a9012e00a859b12da0f1c0258589014613f44fd80b1006d012e017801b03f2005606d801500310126018801b009202a2000c58900960002061c3b912da036424340bd86a6350450f40b5865a16244fd859b01fa009204cc45f1ad20262058c5a7122e243a030c59100c101b617a806c815b15cc056400789e2001a050c397014102b62b580c280f702b4412807b096a12ac4a980e112b102b64ae84b1104902ae18080e880c3162c1f184e91ac635442d585cb07460e4403082f8808716244da403385e2010a00cc9610212215a00ac15d002a047403540158b2600543408008801b09844d6400b901200ca004c0cf015a02c41da858f0f66169c41485890a8202d400480190b9603bc2de8807064e02ac2e186910c820c1c737800d044e054c005883c815702d441485410b1200242e585bd100e1ecc2d380ab003203bc1da80ad0162151c05e883d001a190c34281ec816b0ecc05680b101560ed44148541021e07ac45c80d4815b002406787b31052102c06a85410b2a161c2d3870109d2012c4ee40778af214b42a180ad07b60cb41ca80771b6a105434d81ad0ac606e203bc5af01ea01dc12d80b507ae09c207ac5a70af215c42d280971a963614221851911f606f204bc013012e1f9401b40b790b603d425884ab096a269c4d080e11321027e05b8d1d013d043e157857c813b15cc2c0809d146d043623f847d03b503b600d80ec82170b1c6ab40cb863a0d5c065404d8b3601340fb40cb8196027a042c67d010a117c00e81db01c904162cd81048087070c0214109896a12ac25b898f133a19f44bc40958caa)) (q (ReplayFast.packedGroup 4 0x164c00281f50d4a0ad422e800f028e098400382b2800b1a94002800f8cd6002c30180db0061002e00c800f0016180c22e839d0c8e0e4407880f8801f006403580b7059e000a005c009001625da003c007047d003601d80028017173c0014007800629d42b682608007000c00480070106117c4e8807a800f0104258805480071a044138003104e12ac25884b712b6257c070894e800712d44aa4001800219ac00186030732046c07f817f072e173c05940018112000c00086a5000b164c17c82a48007180c335811700160e2422e82630b9e001403880030181001629f802b011602ec35780070029000e005853f071200142e780030b1608e40498367002a0fd40428597013d002e2e7800f0d4a0034005838908ba098c001898900b608dc048400f80160e2422e82630006004c06f866b0b9e00441cb8005000611742c58261001e006c2d9847b1359004e0088389009e0302008c00b07120e5c22e82630006004430d805a802300141cb845d04c6162c2b4800f8b26173c006c09901f1002e2e780010016282c00680110192003a008c00b001a19ac0108117071211741318005000201bc023823700ca148410781e8801b1174130800b08ba0ce41c48397000a162c22e80fb0b2626b2005c39708ba098c2e789b904d2002c00683970b9e) (ReplayFast.packedGroup 0 0x20024340800a8003002c335800308f6128c2d58001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30419 : (runProg 6 (evenMask 217) (s30419,get4 s30419 0) p30419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h75 h78 h84 h90 h107 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s30419 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4968 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u51 51),Z6118,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1924,(R Z7241 u75 75),Z1924,Z1924⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5256 u36 36) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z6384,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7516,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3823⟩,⟨⟨(R u65 Z421 65),(R Z5536 u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6720,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2607 u116 116),Z4344⟩,⟨⟨(R u46 Z667 46),(R Z5766 u60 60),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1703 65),Z6937,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2962 121),(R (R Z4704 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4994 u36 36) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z6176 u75 75),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1977,Z7309,Z1977,Z1977⟩,Z3471⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5361 u36 36) u60 60) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1177,Z6464,Z1177,Z1177⟩,⟨(R Z2346 u110 110),(R Z7619 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z4010⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5579 u51 51) u60 60),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1554,(R Z6783 u28 28),Z1554,Z1554⟩,(R Z2664 u116 116),Z4405⟩,⟨⟨(R u71 Z746 71),(R (R Z5830 u51 51) u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z7031 u108 108),Z1757,Z1757⟩,(R (R Z3121 u108 108) u116 116),Z4799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5020 u78 78) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z6244,Z1074,Z1074⟩,⟨(R u71 Z2018 71),(R Z7384 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3591⟩,⟨⟨(R u71 Z328 71),(R Z5437 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z6536 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R Z7694 u28 28),Z2425,Z2425⟩,(R (R Z4102 u51 51) u78 78)⟩,⟨⟨Z564,(R Z5636 u60 60),Z564,Z564⟩,⟨(R Z1604 u127 127),(R Z6835 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u126 Z2815 126),(R (R Z4508 u36 36) u60 60)⟩,⟨⟨Z802,Z5976,Z802,Z802⟩,⟨(R u107 Z1808 107),Z7069,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3231,(R Z4883 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5056 u60 60) u78 78) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z6312 u28 28),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z7458,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3644⟩,⟨⟨(R u7 Z344 7),(R Z5499 u51 51),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z6628,Z1376,Z1376⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7772 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,(R Z4252 u127 127)⟩,⟨⟨Z621,(R (R (R Z5696 u36 36) u50 50) u60 60),Z621,Z621⟩,⟨Z1654,(R Z6891 u28 28),Z1654,Z1654⟩,(R u56 Z2888 56),Z4636⟩,⟨⟨(R u65 Z851 65),Z6048,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z7159 u108 108),Z1885,Z1885⟩,Z3333,(R (R Z4945 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4975 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z6128,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R (R (R Z7253 u28 28) u75 75) u108 108),Z1931,Z1931⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5266 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z6408,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z7536,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3868⟩,⟨⟨(R Z436 u75 75),Z5544,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6734,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2612 u116 116),(R Z4368 u127 127)⟩,⟨⟨(R u7 Z713 7),Z5770,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1740,Z6950,Z1740,Z1740⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4730 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5002 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z6192 u75 75),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z7323,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3505⟩,⟨⟨(R u7 Z315 7),(R (R Z5395 u60 60) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6480 u108 108),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7635,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z4035⟩,⟨⟨(R Z517 u43 43),(R (R Z5586 u60 60) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1568,(R Z6796 u28 28),Z1568,Z1568⟩,Z2757,(R Z4420 u127 127)⟩,⟨⟨Z770,(R Z5849 u127 127),Z770,Z770⟩,⟨Z1762,(R Z7039 u75 75),Z1762,Z1762⟩,(R u126 (R u121 Z3157 121) 126),Z4813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5034 u60 60) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z6260,Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z7398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3610⟩,⟨⟨(R u71 Z332 71),(R (R Z5452 u36 36) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z6560 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2434 107),Z7704,(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R (R Z4114 u60 60) u78 78)⟩,⟨⟨Z589,(R (R Z5652 u60 60) u127 127),Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6855,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 Z2827 56),(R Z4535 u51 51)⟩,⟨⟨(R Z807 u78 78),(R Z5992 u28 28),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1851,(R Z7078 u108 108),Z1851,Z1851⟩,(R u126 Z3302 126),(R Z4900 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5214,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z6328,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7485 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3651⟩,⟨⟨(R u71 Z364 71),(R Z5509 u36 36),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1390 u75 75),Z6652,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u121 Z2535 121),(R Z7791 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4294 u51 51) u90 90)⟩,⟨⟨(R Z646 u78 78),Z5710,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1658,Z6895,Z1658,Z1658⟩,(R u121 Z2950 121),(R Z4648 u127 127)⟩,⟨⟨Z859,(R Z6064 u28 28),Z859,Z859⟩,⟨Z1895,(R Z7169 u108 108),Z1895,Z1895⟩,Z3355,(R (R (R Z4951 u78 78) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4981 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z6140,Z969,Z969⟩,⟨Z1954,(R Z7271 u75 75),Z1954,Z1954⟩,Z3430⟩,⟨⟨Z259,(R Z5293 u51 51),Z259,Z259⟩,⟨(R u71 Z1163 71),Z6428,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2299 46),Z7572,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3882⟩,⟨⟨Z456,Z5562,Z456,Z456⟩,⟨Z1496,(R Z6753 u75 75),Z1496,Z1496⟩,Z2656,Z4384⟩,⟨⟨(R u7 Z720 7),(R (R Z5781 u51 51) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z6973,Z1746,Z1746⟩,(R u121 Z3046 121),(R (R Z4745 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5008 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R Z6208 u75 75),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z7329,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3524⟩,⟨⟨(R u71 Z319 71),Z5423,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z6500,Z1222,Z1222⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7651 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,(R Z4062 u78 78)⟩,⟨⟨Z547,(R Z5615 u60 60),Z547,Z547⟩,⟨Z1579,Z6807,Z1579,Z1579⟩,Z2766,(R Z4452 u51 51)⟩,⟨⟨Z775,(R (R (R Z5868 u51 51) u60 60) u127 127),Z775,Z775⟩,⟨(R (R (R Z1789 u36 36) u43 43) u51 51),(R Z7044 u75 75),(R (R (R Z1789 u36 36) u43 43) u51 51),(R (R (R Z1789 u36 36) u43 43) u51 51)⟩,(R u126 Z3200 126),Z4828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5038 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z6276,Z1103,Z1103⟩,⟨Z2058,(R Z7430 u108 108),Z2058,Z2058⟩,Z3615⟩,⟨⟨(R u7 Z336 7),Z5469,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6580,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2458 46),(R Z7723 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z4200⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z5662 u36 36) u127 127),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1637,(R Z6878 u108 108),Z1637,Z1637⟩,Z2864,Z4560⟩,⟨⟨(R u1 Z814 1),(R Z6016 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7103 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3319,(R Z4929 u78 78)⟩⟩,⟨⟨⟨Z182,Z5224,Z182,Z182⟩,⟨Z1126,Z6348,Z1126,Z1126⟩,⟨Z2151,(R Z7502 u28 28),Z2151,Z2151⟩,Z3689⟩,⟨⟨(R u71 Z368 71),(R Z5515 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1426,Z6672,Z1426,Z1426⟩,⟨(R u121 Z2544 121),(R Z7829 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4316⟩,⟨⟨Z651,(R Z5726 u50 50),Z651,Z651⟩,⟨(R u1 Z1672 1),Z6900,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2954 121),(R Z4668 u60 60)⟩,⟨⟨Z909,Z6084,Z909,Z909⟩,⟨Z1903,(R Z7185 u75 75),Z1903,Z1903⟩,Z3375,(R Z4958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4987 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),(R Z6156 u108 108),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1972 u110 110),Z7295,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3446⟩,⟨⟨Z270,(R Z5336 u90 90),Z270,Z270⟩,⟨(R u71 Z1171 71),Z6448,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,Z7579,Z2336,Z2336⟩,(R Z3976 u78 78)⟩,⟨⟨Z481,(R Z5570 u60 60),Z481,Z481⟩,⟨(R u126 Z1530 126),(R Z6775 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2660 u116 116),Z4396⟩,⟨⟨(R u71 Z733 71),(R Z5821 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1753,(R Z7000 u28 28),Z1753,Z1753⟩,(R u121 Z3059 121),Z4776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5015 u50 50) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,(R Z6224 u75 75),Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R (R Z7358 u28 28) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3566⟩,⟨⟨(R u71 Z324 71),Z5427,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6516,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2401,(R Z7674 u108 108),Z2401,Z2401⟩,(R Z4082 u78 78)⟩,⟨⟨Z553,(R Z5630 u60 60),Z553,Z553⟩,⟨Z1600,(R Z6825 u108 108),Z1600,Z1600⟩,Z2771,(R Z4468 u127 127)⟩,⟨⟨Z782,Z5960,Z782,Z782⟩,⟨(R u107 Z1796 107),Z7056,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u126 Z3206 126),Z4855⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5047 u51 51) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z6296,Z1107,Z1107⟩,⟨(R Z2080 u120 120),Z7443,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3632⟩,⟨⟨(R u7 Z340 7),(R Z5487 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z6600,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2467 46),(R (R Z7737 u28 28) u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,(R Z4232 u50 50)⟩,⟨⟨Z609,(R (R Z5681 u36 36) u50 50),Z609,Z609⟩,⟨Z1643,Z6887,Z1643,Z1643⟩,(R (R Z2876 u120 120) u127 127),(R Z4586 u127 127)⟩,⟨⟨(R u65 Z843 65),Z6032,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,(R Z7141 u108 108),Z1874,Z1874⟩,Z3323,(R (R Z4935 u60 60) u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5234 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1132 7),(R Z6364 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u110 110),(R Z7512 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3753⟩,⟨⟨(R u1 Z389 1),(R Z5524 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6692 u108 108),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2551 121),(R Z7839 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4330⟩,⟨⟨Z657,(R (R Z5741 u50 50) u60 60),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z6922 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2958 121),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6108,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1920,(R Z7204 u75 75),Z1920,Z1920⟩,Z3382,(R (R Z4964 u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4969 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z6120,Z954,Z954⟩,⟨Z1925,(R Z7243 u75 75),Z1925,Z1925⟩,Z3390⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5260,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z6392,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z7517,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3854⟩,⟨⟨(R u65 Z422 65),(R Z5537 u51 51),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z6727 u108 108),Z1447,Z1447⟩,(R Z2608 u116 116),Z4356⟩,⟨⟨Z705,(R Z5767 u127 127),Z705,Z705⟩,⟨(R Z1734 u36 36),(R Z6942 u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2963 121),(R (R Z4707 u51 51) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4995 u36 36) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z6180 u75 75),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u7 Z1981 7),(R Z7310 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3472⟩,⟨⟨(R u7 Z304 7),(R Z5374 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z6468,Z1182,Z1182⟩,⟨Z2347,(R Z7627 u108 108),Z2347,Z2347⟩,Z4012⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5580 u51 51) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1557,(R Z6789 u108 108),Z1557,Z1557⟩,Z2665,Z4406⟩,⟨⟨(R u71 Z751 71),(R (R Z5831 u51 51) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z7033 u108 108),Z1758,Z1758⟩,(R (R Z3123 u108 108) u116 116),Z4800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5029 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z6248,Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z7388 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3593⟩,⟨⟨(R u71 Z329 71),Z5439,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R Z6544 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2427 u43 43),(R Z7696 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,(R (R Z4103 u51 51) u78 78)⟩,⟨⟨Z583,(R (R Z5642 u50 50) u127 127),Z583,Z583⟩,⟨(R Z1605 u127 127),Z6838,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u126 Z2816 126),(R (R Z4510 u36 36) u127 127)⟩,⟨⟨Z803,Z5980,Z803,Z803⟩,⟨Z1814,Z7070,Z1814,Z1814⟩,(R (R Z3233 u61 61) u64 64),Z4885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5206 u60 60) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z6316,Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R Z7470 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3645⟩,⟨⟨(R u71 Z361 71),(R (R Z5502 u51 51) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,Z6632,Z1378,Z1378⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7783 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,(R Z4274 u90 90)⟩,⟨⟨Z623,(R (R Z5698 u36 36) u51 51),Z623,Z623⟩,⟨Z1655,Z6892,Z1655,Z1655⟩,(R u56 (R u52 Z2897 52) 56),(R Z4644 u60 60)⟩,⟨⟨(R u65 Z853 65),Z6052,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z7163 u108 108),Z1888,Z1888⟩,Z3341,(R (R (R Z4946 u50 50) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4977 u60 60) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R Z6132 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u46 Z1933 46),(R (R Z7261 u75 75) u108 108),(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5270,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6412 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z7553 u108 108),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3875⟩,⟨⟨Z440,Z5547,Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6738 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2651,Z4369⟩,⟨⟨(R u7 Z714 7),(R Z5772 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R Z6955 u108 108),Z1741,Z1741⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4732 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5004 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R (R Z6196 u28 28) u75 75),Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z7325,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3519⟩,⟨⟨(R u7 Z316 7),(R (R Z5401 u60 60) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1197 56),Z6484,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7638,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,(R Z4042 u60 60)⟩,⟨⟨(R Z518 u43 43),Z5601,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1574,Z6797,Z1574,Z1574⟩,Z2758,Z4428⟩,⟨⟨Z771,(R (R Z5852 u60 60) u127 127),Z771,Z771⟩,⟨Z1765,(R Z7041 u75 75),Z1765,Z1765⟩,(R u126 Z3195 126),Z4816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5035 u78 78) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z6264,Z1082,Z1082⟩,⟨Z2030,Z7402,Z2030,Z2030⟩,Z3611⟩,⟨⟨(R u71 Z333 71),Z5456,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z6568 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2440 107),(R Z7708 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R (R Z4116 u60 60) u78 78)⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5656 u36 36),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6859 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 Z2828 56),(R Z4536 u51 51)⟩,⟨⟨(R Z808 u78 78),Z5996,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1857,Z7082,Z1857,Z1857⟩,(R u126 Z3303 126),(R Z4923 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5221 u127 127),Z141,Z141⟩,⟨Z1123,Z6332,Z1123,Z1123⟩,⟨(R u121 Z2126 121),Z7490,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3663⟩,⟨⟨(R u71 Z365 71),Z5510,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1391 u75 75),Z6656,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2538 121),(R Z7793 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4306 u60 60) u90 90)⟩,⟨⟨(R Z647 u78 78),(R Z5715 u60 60),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1659,Z6896,Z1659,Z1659⟩,(R u121 Z2951 121),(R Z4656 u51 51)⟩,⟨⟨Z864,Z6068,Z864,Z864⟩,⟨Z1897,(R Z7174 u75 75),Z1897,Z1897⟩,Z3359,(R Z4952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4983 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z971 20),Z6144,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1957,(R (R Z7279 u75 75) u108 108),Z1957,Z1957⟩,Z3441⟩,⟨⟨Z267,(R Z5308 u60 60),Z267,Z267⟩,⟨(R u71 Z1165 71),Z6432,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2304 46),(R Z7574 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3883⟩,⟨⟨Z459,(R Z5564 u60 60),Z459,Z459⟩,⟨Z1497,(R (R Z6754 u28 28) u75 75),Z1497,Z1497⟩,Z2657,Z4390⟩,⟨⟨(R u7 Z722 7),(R Z5785 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1749,(R Z6978 u108 108),Z1749,Z1749⟩,(R u121 (R u107 Z3047 107) 121),(R Z4747 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5010 u60 60) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R Z6212 u75 75),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z7333 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3530⟩,⟨⟨(R u71 Z320 71),Z5424,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z6504,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7654,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,(R Z4064 u78 78)⟩,⟨⟨Z548,(R Z5616 u127 127),Z548,Z548⟩,⟨Z1580,(R Z6808 u28 28),Z1580,Z1580⟩,Z2767,Z4456⟩,⟨⟨Z777,(R (R Z5871 u60 60) u127 127),Z777,Z777⟩,⟨(R (R (R Z1790 u36 36) u43 43) u51 51),(R (R Z7049 u75 75) u108 108),(R (R (R Z1790 u36 36) u43 43) u51 51),(R (R (R Z1790 u36 36) u43 43) u51 51)⟩,(R u126 Z3201 126),(R Z4832 u50 50)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5040 u60 60) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R Z6280 u108 108),Z1104,Z1104⟩,⟨Z2067,(R Z7434 u28 28),Z2067,Z2067⟩,Z3616⟩,⟨⟨(R u7 Z337 7),(R Z5483 u51 51),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z6584,Z1341,Z1341⟩,⟨Z2459,(R Z7727 u108 108),Z2459,Z2459⟩,Z4204⟩,⟨⟨Z599,(R (R Z5666 u36 36) u50 50),Z599,Z599⟩,⟨Z1638,(R Z6884 u75 75),Z1638,Z1638⟩,(R (R Z2872 u120 120) u127 127),Z4564⟩,⟨⟨(R u1 Z817 1),Z6020,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7114 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3320,(R Z4930 u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5227,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,Z6352,Z1127,Z1127⟩,⟨Z2171,Z7504,Z2171,Z2171⟩,Z3691⟩,⟨⟨(R u71 Z369 71),Z5517,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1427,(R Z6676 u108 108),Z1427,Z1427⟩,⟨(R u121 Z2547 121),(R Z7833 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4320⟩,⟨⟨Z653,(R Z5730 u60 60),Z653,Z653⟩,⟨(R u65 Z1689 65),(R (R Z6913 u75 75) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2955 121),(R (R Z4676 u50 50) u51 51)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6092,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1905,(R (R Z7192 u28 28) u75 75),Z1905,Z1905⟩,Z3376,(R Z4959 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4989 u60 60) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z6160,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1974 u110 110),Z7298,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3447⟩,⟨⟨(R Z294 u78 78),(R Z5342 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1172 71),Z6452,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2342 u110 110),(R Z7584 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3986 u90 90)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5571 u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z6779,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2661 u116 116),(R Z4397 u50 50)⟩,⟨⟨(R u71 Z739 71),(R Z5822 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R Z7005 u108 108),Z1754,Z1754⟩,(R u121 (R u107 Z3060 107) 121),(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5016 u51 51) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z6232 u75 75),Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z7366 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3572⟩,⟨⟨(R u71 Z325 71),(R Z5429 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6520 u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2404,(R Z7682 u108 108),Z2404,Z2404⟩,(R Z4084 u78 78)⟩,⟨⟨Z555,(R Z5631 u127 127),Z555,Z555⟩,⟨(R Z1601 u127 127),(R Z6829 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u126 Z2803 126),(R Z4472 u36 36)⟩,⟨⟨Z783,(R Z5964 u75 75),Z783,Z783⟩,⟨Z1797,Z7059,Z1797,Z1797⟩,(R u126 Z3208 126),Z4864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5049 u51 51) u60 60) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z6300,Z1108,Z1108⟩,⟨(R Z2081 u120 120),(R (R Z7449 u28 28) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3633⟩,⟨⟨(R u7 Z341 7),(R Z5492 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1368,Z6604,Z1368,Z1368⟩,⟨Z2472,(R Z7740 u28 28),Z2472,Z2472⟩,(R Z4236 u51 51)⟩,⟨⟨Z615,(R (R Z5685 u36 36) u60 60),Z615,Z615⟩,⟨Z1649,Z6888,Z1649,Z1649⟩,(R Z2877 u127 127),Z4624⟩,⟨⟨(R u65 Z845 65),(R Z6036 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z7148 u108 108),Z1876,Z1876⟩,Z3325,(R (R Z4936 u78 78) u127 127)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5245 u60 60),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1135 7),Z6368,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7513,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3754⟩,⟨⟨(R u1 Z392 1),(R (R Z5527 u36 36) u51 51),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6700 u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2556,(R Z7845 u108 108),Z2556,Z2556⟩,Z4332⟩,⟨⟨(R u46 Z661 46),(R (R Z5745 u51 51) u60 60),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1698 65),Z6923,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2959 121),(R (R Z4692 u50 50) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6112,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1921,(R (R Z7211 u75 75) u108 108),Z1921,Z1921⟩,Z3384,(R (R Z4965 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4971 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,Z6122,Z958,Z958⟩,⟨(R u46 Z1926 46),(R (R Z7244 u75 75) u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3413⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5262 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z6400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z7518 u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3861⟩,⟨⟨(R u65 Z430 65),Z5538,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z6732,Z1461,Z1461⟩,(R Z2610 u116 116),(R Z4362 u60 60)⟩,⟨⟨(R u7 Z707 7),(R Z5768 u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6948,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u121 Z2964 121),(R Z4716 u60 60)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4996 u36 36) u50 50) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z6184 u75 75),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u7 Z1984 7),(R Z7316 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3501⟩,⟨⟨(R u7 Z305 7),(R Z5375 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1187 20),Z6472,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7633 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z4020⟩,⟨⟨Z514,(R Z5582 u60 60),Z514,Z514⟩,⟨Z1560,Z6793,Z1560,Z1560⟩,Z2735,Z4408⟩,⟨⟨(R Z754 u75 75),(R (R Z5837 u60 60) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1760,(R Z7037 u75 75),Z1760,Z1760⟩,(R u126 (R u121 Z3155 121) 126),Z4809⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5030 u50 50) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z6252,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z7392 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3608⟩,⟨⟨(R u71 Z330 71),(R Z5441 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z6548 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2428 107),(R Z7701 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,(R (R Z4104 u51 51) u78 78)⟩,⟨⟨Z584,(R (R Z5645 u51 51) u60 60),Z584,Z584⟩,⟨Z1606,(R (R Z6844 u28 28) u108 108),Z1606,Z1606⟩,(R u126 Z2818 126),Z4516⟩,⟨⟨(R Z805 u78 78),Z5984,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1845,Z7071,Z1845,Z1845⟩,(R (R Z3234 u61 61) u64 64),(R Z4887 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5208,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,Z6320,Z1116,Z1116⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7475 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3647⟩,⟨⟨(R u71 Z362 71),(R Z5504 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1388 u75 75),Z6636,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2504 u110 110),(R Z7787 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R Z4276 u90 90)⟩,⟨⟨Z625,(R (R (R Z5701 u36 36) u51 51) u127 127),Z625,Z625⟩,⟨Z1656,Z6893,Z1656,Z1656⟩,(R u57 Z2941 57),(R Z4645 u127 127)⟩,⟨⟨(R u65 Z854 65),Z6056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z7166,Z1893,Z1893⟩,Z3351,(R (R Z4948 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4978 u78 78) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),Z6136,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R Z7262 u75 75),Z1937,Z1937⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5288,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z6416,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z7561 u108 108),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3880⟩,⟨⟨Z452,Z5559,Z452,Z452⟩,⟨Z1487,Z6739,Z1487,Z1487⟩,Z2652,Z4372⟩,⟨⟨(R u7 Z716 7),(R Z5773 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z6967 u108 108),Z1743,Z1743⟩,Z3018,(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5005 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z6200 u75 75),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z7326,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3521⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5406 u50 50) u60 60) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),Z6492,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7639 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R Z519 u43 43),Z5610,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1577,(R Z6802 u108 108),Z1577,Z1577⟩,Z2761,Z4440⟩,⟨⟨Z772,(R (R (R Z5855 u50 50) u51 51) u60 60),Z772,Z772⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z7042 u75 75),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u126 Z3197 126),Z4822⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5036 u50 50) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z6268,Z1088,Z1088⟩,⟨(R u56 Z2044 56),(R Z7407 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3613⟩,⟨⟨Z334,(R Z5459 u51 51),Z334,Z334⟩,⟨(R Z1282 u90 90),Z6572,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2451 u127 127),(R Z7719 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4196⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5657 u36 36) u50 50),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6870 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 Z2833 56),(R Z4546 u60 60)⟩,⟨⟨(R Z810 u78 78),Z6008,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1865 u108 108) u116 116),Z7084,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u126 Z3306 126),(R Z4926 u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5222,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1124,(R Z6336 u108 108),Z1124,Z1124⟩,⟨(R u121 Z2128 121),(R Z7491 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3665⟩,⟨⟨(R u71 Z366 71),Z5513,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1392 u75 75),(R Z6660 u108 108),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u121 Z2541 121),Z7811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4308 u60 60) u90 90)⟩,⟨⟨(R Z649 u78 78),(R Z5716 u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1663 1),(R Z6897 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2952 121),Z4660⟩,⟨⟨(R u20 Z875 20),Z6076,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1898,(R Z7179 u75 75),Z1898,Z1898⟩,Z3372,(R Z4953 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4984 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),Z6146,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1963,(R (R Z7287 u75 75) u108 108),Z1963,Z1963⟩,Z3443⟩,⟨⟨Z268,(R Z5323 u90 90),Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z6436 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,Z7575,Z2310,Z2310⟩,Z3886⟩,⟨⟨Z462,(R Z5565 u127 127),Z462,Z462⟩,⟨Z1498,(R (R Z6760 u75 75) u108 108),Z1498,Z1498⟩,Z2658,Z4392⟩,⟨⟨(R u7 Z723 7),(R (R Z5788 u60 60) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R Z6988 u108 108),Z1750,Z1750⟩,(R u121 Z3048 121),(R (R Z4749 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5013 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z6216 u75 75),Z1053,Z1053⟩,⟨(R u7 Z1997 7),(R Z7339 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3563⟩,⟨⟨(R u71 Z321 71),(R Z5425 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6508,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7656 u108 108),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,(R Z4068 u78 78)⟩,⟨⟨Z550,Z5625,Z550,Z550⟩,⟨Z1585,Z6812,Z1585,Z1585⟩,Z2769,(R Z4462 u60 60)⟩,⟨⟨Z779,Z5956,Z779,Z779⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z7052 u75 75),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,(R u126 Z3203 126),Z4834⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5041 u78 78) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z6284,Z1105,Z1105⟩,⟨Z2071,Z7439,Z2071,Z2071⟩,Z3619⟩,⟨⟨(R u7 Z338 7),Z5484,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z6588 u108 108),Z1358,Z1358⟩,⟨Z2461,(R Z7729 u108 108),Z2461,Z2461⟩,(R Z4208 u36 36)⟩,⟨⟨Z605,(R (R Z5670 u36 36) u60 60),Z605,Z605⟩,⟨Z1639,Z6885,Z1639,Z1639⟩,(R (R Z2873 u120 120) u127 127),(R Z4571 u51 51)⟩,⟨⟨(R u1 Z823 1),Z6028,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z7124 u108 108),Z1871,Z1871⟩,Z3321,(R (R Z4931 u50 50) u78 78)⟩⟩,⟨⟨⟨Z189,Z5231,Z189,Z189⟩,⟨Z1128,Z6356,Z1128,Z1128⟩,⟨(R (R Z2183 u108 108) u110 110),Z7507,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3696⟩,⟨⟨(R u71 Z370 71),(R Z5519 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1430,Z6680,Z1430,Z1430⟩,⟨(R u121 Z2548 121),Z7836,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4322 u36 36)⟩,⟨⟨Z654,(R Z5731 u127 127),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6919,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2956 121),(R Z4680 u50 50)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6100,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1911,(R (R Z7198 u75 75) u108 108),Z1911,Z1911⟩,Z3378,(R (R Z4961 u51 51) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4990 u78 78) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z6168,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1975 u110 110),(R Z7303 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3469⟩,⟨⟨(R Z295 u78 78),(R Z5344 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),(R Z6456 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2344 u110 110),(R Z7601 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3988 u90 90)⟩,⟨⟨(R Z488 u78 78),(R (R Z5576 u50 50) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1541 126),Z6780,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2662 u116 116),(R Z4400 u50 50)⟩,⟨⟨(R u71 Z740 71),(R (R Z5826 u50 50) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z7023 u108 108),Z1755,Z1755⟩,(R (R Z3118 u108 108) u116 116),(R Z4795 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5017 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,Z6236,Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z7367,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3575⟩,⟨⟨(R u71 Z326 71),(R Z5430 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),Z6524,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2415,(R Z7684 u108 108),Z2415,Z2415⟩,(R Z4092 u78 78)⟩,⟨⟨Z557,(R Z5632 u50 50),Z557,Z557⟩,⟨(R Z1602 u127 127),Z6830,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u126 Z2806 126),(R (R Z4495 u36 36) u51 51)⟩,⟨⟨Z790,Z5968,Z790,Z790⟩,⟨(R u107 Z1799 107),(R Z7064 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 (R Z3210 u110 110) 126),(R Z4866 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5050 u51 51) u78 78) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,Z6304,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7456,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3635⟩,⟨⟨(R u7 Z342 7),(R Z5495 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z6608,Z1369,Z1369⟩,⟨Z2489,(R (R Z7755 u28 28) u108 108),Z2489,Z2489⟩,Z4240⟩,⟨⟨Z618,(R (R Z5687 u36 36) u50 50),Z618,Z618⟩,⟨Z1650,Z6889,Z1650,Z1650⟩,(R u56 (R u52 Z2884 52) 56),(R Z4631 u51 51)⟩,⟨⟨(R u65 Z847 65),Z6040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,(R Z7154 u108 108),Z1877,Z1877⟩,Z3326,(R (R Z4942 u78 78) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5246 u127 127),Z194,Z194⟩,⟨(R u7 Z1137 7),Z6376,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2226 107),Z7514,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3756⟩,⟨⟨(R u1 Z398 1),(R (R Z5531 u36 36) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1443 u90 90),Z6708,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2596,(R Z7850 u108 108),Z2596,Z2596⟩,Z4338⟩,⟨⟨Z663,(R (R Z5746 u51 51) u127 127),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z6928 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2960 121),(R Z4696 u51 51)⟩,⟨⟨(R u20 Z919 20),Z6114,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1922,(R (R Z7234 u75 75) u108 108),Z1922,Z1922⟩,Z3385,(R Z4966 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4972 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,Z6124,Z961,Z961⟩,⟨Z1928,(R Z7247 u75 75),Z1928,Z1928⟩,Z3422⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5263 u51 51),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z6404,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z7535 u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3866⟩,⟨⟨(R u65 Z431 65),Z5543,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6733,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2611,(R Z4364 u60 60)⟩,⟨⟨(R u7 Z710 7),(R Z5769 u51 51),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z6949 u28 28),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5000 u36 36) u60 60) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z6188 u75 75),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z7320,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3503⟩,⟨⟨(R u7 Z306 7),(R (R Z5380 u60 60) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),Z6476,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7634,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,(R Z4026 u50 50)⟩,⟨⟨(R Z515 u43 43),(R Z5583 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1566,Z6795,Z1566,Z1566⟩,Z2751,(R Z4416 u60 60)⟩,⟨⟨Z758,(R (R Z5845 u51 51) u60 60),Z758,Z758⟩,⟨Z1761,(R Z7038 u75 75),Z1761,Z1761⟩,(R u126 (R u121 Z3156 121) 126),(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5032 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R Z6256 u28 28),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z7394 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3609⟩,⟨⟨(R u71 Z331 71),(R Z5442 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z6552 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2432 107),Z7702,(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R Z4108 u78 78)⟩,⟨⟨Z586,(R Z5649 u127 127),Z586,Z586⟩,⟨Z1614,(R Z6852 u108 108),Z1614,Z1614⟩,Z2825,Z4524⟩,⟨⟨(R Z806 u78 78),Z5988,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1848,Z7073,Z1848,Z1848⟩,(R (R Z3235 u61 61) u64 64),(R Z4899 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5209,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,Z6324,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7482,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3649⟩,⟨⟨(R u71 Z363 71),(R Z5505 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z6644,Z1389,Z1389⟩,⟨(R (R Z2506 u108 108) u110 110),Z7788,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,(R Z4284 u90 90)⟩,⟨⟨Z644,(R (R (R Z5707 u36 36) u60 60) u127 127),Z644,Z644⟩,⟨Z1657,Z6894,Z1657,Z1657⟩,(R u121 Z2949 121),(R Z4646 u127 127)⟩,⟨⟨(R u65 Z856 65),Z6060,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z7167 u108 108),Z1894,Z1894⟩,Z3353,(R (R (R Z4950 u60 60) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4979 u36 36) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z6138,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1951,(R Z7264 u75 75),Z1951,Z1951⟩,Z3428⟩,⟨⟨Z247,(R Z5290 u60 60),Z247,Z247⟩,⟨(R u71 Z1161 71),Z6424,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z7569,Z2295,Z2295⟩,Z3881⟩,⟨⟨Z453,(R Z5561 u51 51),Z453,Z453⟩,⟨Z1495,(R Z6744 u108 108),Z1495,Z1495⟩,Z2655,Z4380⟩,⟨⟨(R u7 Z719 7),(R (R Z5777 u50 50) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z6972 u28 28),Z1744,Z1744⟩,(R u57 Z3031 57),(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5006 u50 50) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z6204 u75 75),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z7328 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3522⟩,⟨⟨(R u71 Z318 71),(R (R Z5414 u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6496 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7642,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨Z546,(R Z5612 u51 51),Z546,Z546⟩,⟨Z1578,Z6806,Z1578,Z1578⟩,Z2764,(R Z4448 u50 50)⟩,⟨⟨Z774,(R (R Z5864 u51 51) u60 60),Z774,Z774⟩,⟨(R (R Z1788 u36 36) u51 51),(R (R Z7043 u28 28) u75 75),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R u126 Z3199 126),(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5037 u51 51) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6272,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2052 u36 36),(R Z7419 u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3614⟩,⟨⟨(R u7 Z335 7),Z5466,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6576,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2454,Z7722,Z2454,Z2454⟩,Z4197⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5661 u36 36) u60 60),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1633,(R Z6874 u108 108),Z1633,Z1633⟩,Z2839,(R Z4548 u60 60)⟩,⟨⟨Z811,Z6012,Z811,Z811⟩,⟨(R Z1866 u108 108),(R Z7091 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3318,(R Z4927 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z5223 u36 36),Z178,Z178⟩,⟨Z1125,Z6340,Z1125,Z1125⟩,⟨Z2136,Z7501,Z2136,Z2136⟩,Z3668⟩,⟨⟨(R u71 Z367 71),Z5514,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1393 u75 75),Z6664,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2542 121),(R Z7812 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4313⟩,⟨⟨(R Z650 u78 78),Z5725,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1666 1),Z6898,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2953 121),(R Z4666 u60 60)⟩,⟨⟨Z897,Z6080,Z897,Z897⟩,⟨Z1902,(R (R Z7184 u75 75) u108 108),Z1902,Z1902⟩,Z3373,(R Z4956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4985 u50 50) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z6148,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1971 u110 110),(R (R Z7289 u75 75) u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3445⟩,⟨⟨Z269,(R Z5330 u90 90),Z269,Z269⟩,⟨(R u71 Z1169 71),Z6440,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2332,(R Z7578 u28 28),Z2332,Z2332⟩,(R Z3974 u78 78)⟩,⟨⟨Z470,Z5568,Z470,Z470⟩,⟨Z1499,Z6768,Z1499,Z1499⟩,Z2659,Z4393⟩,⟨⟨(R u7 Z725 7),Z5819,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,(R (R Z6997 u28 28) u108 108),Z1752,Z1752⟩,(R u121 (R u107 Z3058 107) 121),Z4770⟩⟩,⟨⟨⟨Z35,(R Z5014 u78 78),Z35,Z35⟩,⟨Z1054,(R (R Z6220 u75 75) u108 108),Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z7349 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3564⟩,⟨⟨(R u71 Z322 71),(R Z5426 u51 51),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6512,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7659,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,(R Z4072 u78 78)⟩,⟨⟨Z551,Z5628,Z551,Z551⟩,⟨Z1591,Z6817,Z1591,Z1591⟩,Z2770,(R Z4464 u60 60)⟩,⟨⟨Z780,Z5958,Z780,Z780⟩,⟨(R u107 Z1793 107),Z7055,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u126 Z3204 126),(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5045 u50 50) u60 60) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,Z6292,Z1106,Z1106⟩,⟨(R Z2079 u120 120),(R Z7440 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3620⟩,⟨⟨(R u7 Z339 7),(R Z5486 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z6592,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,Z7731,Z2463,Z2463⟩,Z4224⟩,⟨⟨Z606,(R Z5680 u36 36),Z606,Z606⟩,⟨Z1640,Z6886,Z1640,Z1640⟩,(R (R Z2875 u120 120) u127 127),(R Z4584 u60 60)⟩,⟨⟨(R u65 Z840 65),Z6030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,(R (R Z7133 u28 28) u108 108),Z1873,Z1873⟩,Z3322,(R Z4933 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5233 u60 60),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z6360,Z1129,Z1129⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7508 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3732⟩,⟨⟨Z387,(R Z5520 u127 127),Z387,Z387⟩,⟨Z1439,Z6688,Z1439,Z1439⟩,⟨(R u121 Z2550 121),(R Z7837 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4328⟩,⟨⟨(R u46 Z656 46),(R Z5736 u60 60),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1694 65),Z6920,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2957 121),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R Z913 u84 84),(R Z6104 u75 75),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,(R Z7201 u75 75),Z1919,Z1919⟩,Z3380,(R Z4962 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4991 u36 36) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z982 20),(R Z6172 u75 75),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1976 u110 110),Z7307,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3470⟩,⟨⟨Z296,(R (R Z5350 u60 60) u90 90),Z296,Z296⟩,⟨(R u71 Z1175 71),Z6460,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2345 u110 110),Z7602,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3996⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5577 u51 51),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1553,Z6782,Z1553,Z1553⟩,(R Z2663 u116 116),(R Z4404 u51 51)⟩,⟨⟨(R u71 Z745 71),(R Z5828 u51 51),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z7027 u108 108),Z1756,Z1756⟩,(R Z3120 u108 108),(R (R Z4797 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5019 u60 60) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,Z6240,Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R Z7379 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3589⟩,⟨⟨(R u71 Z327 71),Z5435,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z6532,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2423 u43 43),(R Z7692 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R Z4096 u78 78)⟩,⟨⟨Z561,Z5634,Z561,Z561⟩,⟨(R Z1603 u127 127),Z6834,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u126 Z2807 126),(R (R Z4506 u36 36) u60 60)⟩,⟨⟨Z791,Z5972,Z791,Z791⟩,⟨(R u107 Z1805 107),Z7068,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3230,Z4879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5053 u78 78) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,Z6308,Z1113,Z1113⟩,⟨(R u121 Z2115 121),(R Z7457 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3642⟩,⟨⟨(R u7 Z343 7),(R (R Z5498 u50 50) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,Z6620,Z1372,Z1372⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7763 u28 28) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,(R Z4248 u60 60)⟩,⟨⟨Z620,(R (R Z5691 u36 36) u60 60),Z620,Z620⟩,⟨Z1653,Z6890,Z1653,Z1653⟩,(R u56 (R u52 Z2885 52) 56),(R Z4632 u51 51)⟩,⟨⟨(R u65 Z849 65),Z6044,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z7158,Z1879,Z1879⟩,Z3328,(R (R Z4944 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5247 u36 36),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z6380,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2232 107),Z7515,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3757⟩,⟨⟨(R u65 Z418 65),Z5534,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6713,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2605,Z4340⟩,⟨⟨(R u46 Z665 46),Z5761,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1701 65),Z6934,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2961 121),(R (R Z4702 u51 51) u60 60)⟩,⟨⟨(R u20 Z922 20),Z6116,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1923,(R Z7240 u75 75),Z1923,Z1923⟩,Z3386,(R (R Z4967 u36 36) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30419 ok30419)
