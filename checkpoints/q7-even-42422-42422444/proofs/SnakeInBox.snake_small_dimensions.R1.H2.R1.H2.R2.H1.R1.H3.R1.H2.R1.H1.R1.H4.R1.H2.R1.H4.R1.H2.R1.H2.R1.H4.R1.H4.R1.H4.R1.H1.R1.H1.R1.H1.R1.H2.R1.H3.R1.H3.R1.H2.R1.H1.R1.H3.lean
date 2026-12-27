import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s42093 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228185128) (lf 738672809240461334) (lf 90117)) (node (lf 15235080355) (lf 126457528238120) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 123159531028552) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 17114718439) (lf 1103490771363348516) (lf 17114718439) (lf 17114718439))) (node (node (lf 79791760605864921497911300) (lf 14631403659) (lf 130854233047150) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 1026943871886327852) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 15034171498) (lf 6375989319) (lf 6375989319)) (node (lf 25233924200) (lf 1103489673596534846) (lf 25233924200) (lf 25233924200))) (node (node (lf 14026940557) (lf 837753097467363352) (lf 1071965575314260038) (lf 14026940557)) (node (lf 169328347856932) (lf 9150422830154240180278) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040021) (lf 1130485979237498892) (lf 2040021) (lf 2040021)) (node (lf 3326223) (lf 747685508200841224) (lf 3326223) (lf 3326223))) (node (node (lf 10268893321) (lf 837764092583575592) (lf 10268893321) (lf 10268893321)) (node (lf 96111964126363120197550110) (lf 1026937275756085306) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1035953273856082082) (lf 1130511268676403222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 7453160222693544607756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597573) (lf 14630871092) (lf 792716004769005590) (lf 1597573)) (node (lf 94569074278532) (lf 136354475212840) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 1144037464077221960) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153052362329948336) (lf 1130507971215212582) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1269899) (lf 126458468032614) (lf 792723701350400036) (lf 1269899)) (node (lf 6936768500368374268044) (lf 102261695397940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010252492816) (lf 1144040764222718054) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2089087) (lf 134703328591940) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 837753097870065688) (lf 936857581124190278) (lf 12013707411)) (node (lf 135802102669463) (lf 9371846809433940754486) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950489) (lf 1103489670241091596) (lf 16711950489) (lf 16711950489)) (node (lf 3227941) (lf 6494001586253917896712) (lf 3227941) (lf 3227941))) (node (node (lf 120407194820755) (lf 15032811560) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371806279240076607646) (lf 9150611983537613340730) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 909804097522712588) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 116560715268103) (lf 8781559988681230073878) (lf 1409392645)) (node (lf 127005875364007) (lf 123156845461548) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 125358956970084) (lf 14027399305) (lf 14027399305)) (node (lf 2023603) (lf 1103489672254357546) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 1035953267681312868) (lf 891813892429758502) (lf 253963)) (node (lf 7449600047) (lf 15034056756) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 1130488177992351752) (lf 15101206673) (lf 15101206673)) (node (lf 17249018081) (lf 1130534361910591562) (lf 17249018081) (lf 17249018081))) (node (node (lf 954846693886673028) (lf 918844285347495960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 1144034164334379062) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321435) (lf 134700913033236) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 101164197412872) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 1144014369366392872) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 15034056768) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 134701584220202) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309935) (lf 828753600833699860) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 125351036977163) (lf 792724804620124198) (lf 1105927)) (node (lf 10920940892388331929636) (lf 8486403088396713525292) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 112713566560397) (lf 125359359688804) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 1130525564072607792) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 112160386908184) (lf 909820590197129258) (lf 1433735)) (node (lf 11215841098488869093392) (lf 126458870415412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098995421161226388) (lf 1130511267736879112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 6124985639985762959368) (lf 3383707) (lf 3383707))) (node (node (lf 12282175639) (lf 1117009266021957656) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 102261695447098) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321377) (lf 1103503964429336596) (lf 15101321377) (lf 15101321377)) (node (lf 3522875) (lf 6493920523659648335884) (lf 3522875) (lf 3522875))) (node (node (lf 88521290481808) (lf 126450682822696) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840344261) (lf 1035953265466703936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630363545429098538) (lf 138003608764510) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 999880488116797460) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 136348502523944) (lf 7674593214670058078230) (lf 286727)) (node (lf 1351717) (lf 125358553464872) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1117009269243183176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114718383) (lf 1103496268921569316) (lf 17114718383) (lf 17114718383))) (node (node (lf 684626317392527492) (lf 14631469195) (lf 107762877792324) (lf 684626317392527492)) (node (lf 1351106279510458404) (lf 1144037462198173740) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 125358956167268) (lf 14027448519) (lf 14027448519)) (node (lf 2056411) (lf 1130514569895690302) (lf 2056411) (lf 2056411))) (node (node (lf 11879587985) (lf 119856968400920) (lf 122058139566174) (lf 11879587985)) (node (lf 30239992635415) (lf 123157516648502) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843353) (lf 1103472078054785036) (lf 1843353) (lf 1843353)) (node (lf 3277079) (lf 855771899257929736) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 119858310512680) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309487) (lf 1144030866067931194) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727339044) (lf 1130517865746268182) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 792721504743063564) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 136348502523956) (lf 101165136936982) (lf 1204363)) (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 9150620998433449492552) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899))) (node (node (lf 9887652990688889487364) (lf 136354072715384) (lf 1071957877390688292) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 125351036977204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448525) (lf 9150621013826612281444) (lf 14027448525) (lf 14027448525)) (node (lf 1720444884563509310) (lf 1130514570432561222) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161207443) (lf 1008908581313396760) (lf 8191291228506517274698) (lf 14161207443)) (node (lf 135802505322663) (lf 112162400714806) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 1130514566540247052) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 8781397851398063046664) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 136347495333928) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 21475369008) (lf 1116994970223198266) (lf 21475369008) (lf 21475369008)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457381) (lf 828744804740546580) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 1026922976333217803) (lf 738678310154043418) (lf 4630814725)) (node (lf 1035927981531652230) (lf 954863188103839788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486246156383641610) (lf 126458871251046) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1859795) (lf 1130517867088445482) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 126452897759334) (lf 101166210678822) (lf 647199)) (node (lf 16040468655) (lf 125358553464884) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 1130493675550572552) (lf 1745107) (lf 1745107)) (node (lf 3195139) (lf 1130534362313244752) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 8412616101106624823320) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 1144037462869262390) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 1130494775867523092) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 7674728314962298044424) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 119859250151464) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 125358553464896) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498665) (lf 16443179168) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391859) (lf 792714905257377812) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 139647037456448) (lf 891806195445710890) (lf 581639)) (node (lf 90067113590792198824411146) (lf 119860995915820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 139653010849918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040055) (lf 134702926594110) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 1026904284635398168) (lf 7453376415266868084784) (lf 1695919)) (node (lf 97318457409680) (lf 1117018059967332404) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827015) (lf 1130514566271811592) (lf 1827015) (lf 1827015)) (node (lf 3260681) (lf 7453151213295266594824) (lf 3260681) (lf 3260681))) (node (node (lf 6715326495144419672198) (lf 119856968843288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107373) (lf 981894682412384314) (lf 12685107373) (lf 12685107373)) (node (lf 141302345375905) (lf 1130488178931875862) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821472912) (lf 112163608395816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 1144040757645852736) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941733) (lf 138004682506350) (lf 1941733) (lf 1941733)) (node (lf 3441023) (lf 792721505414152214) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 900814492534374444) (lf 7305676347593705472022) (lf 286739)) (node (lf 55528357437477) (lf 139652204838952) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503794375) (lf 1035947774485250120) (lf 15503794375) (lf 15503794375)) (node (lf 17248936145) (lf 134701181108260) (lf 17248936145) (lf 17248936145))) (node (node (lf 900803498022609030) (lf 126458065379430) (lf 1071965573703647302) (lf 900803498022609030)) (node (lf 97318390292621) (lf 116560446799924) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 139652607492202) (lf 14966972619) (lf 14966972619)) (node (lf 2056381) (lf 138001460822078) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 83569997676568) (lf 936853183077679166) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1116992771199598646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101239497) (lf 1103475376589717516) (lf 15101239497) (lf 15101239497)) (node (lf 3162395) (lf 936836692550746120) (lf 3162395) (lf 3162395))) (node (node (lf 10805780617) (lf 1116987273641295912) (lf 10805780617) (lf 10805780617)) (node (lf 140200551866527) (lf 119859250544698) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307497435301) (lf 137998776467478) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342673) (lf 828753600296828940) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 100064618348598) (lf 7453376400973216923670) (lf 1597587)) (node (lf 56628540203047) (lf 139646433312808) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 14631469260) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 137999850209318) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 125359359058020) (lf 8781587017975575740452) (lf 112711552835717)) (node (lf 3288719399) (lf 119860189790260) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 9372063007504822370404) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445881521099734106334) (lf 134703462809670) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1220629) (lf 900803493190172696) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 123159530881078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1130525561656688652) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3457321) (lf 7305703361494888349704) (lf 3457321) (lf 3457321))) (node (node (lf 1812111373) (lf 900819985864507432) (lf 1812111373) (lf 1812111373)) (node (lf 5570601027) (lf 119860189790272) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941383) (lf 1130517866014703642) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359083) (lf 747685509006147604) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 1116994971498381370) (lf 828753601236353050) (lf 13221568645)) (node (lf 57727112241189) (lf 918836590108164140) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 1117018065604640868) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 134702523875376) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 136348770959466) (lf 8781541983078813581350) (lf 1187975)) (node (lf 12819226791) (lf 139652204838964) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 1130496974085505032) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 138004682096744) (lf 3260675) (lf 3260675))) (node (node (lf 10256632912558071889926) (lf 116561923997720) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559979) (lf 1144014369366818870) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587355) (lf 138001058529300) (lf 17114587355) (lf 17114587355)) (node (lf 3506485) (lf 936823496263729160) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 102261695397928) (lf 12819095707) (lf 12819095707)) (node (lf 1459205866317692932) (lf 15034171456) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500738633) (lf 134703329050692) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408249) (lf 101165002719252) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1630343) (lf 123158725189704) (lf 96767761514544) (lf 1630343)) (node (lf 102815948431523) (lf 116559776137260) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 1144039663905783908) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 138002266783818) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 1143997876691861528) (lf 1071953475720249392) (lf 3288473613)) (node (lf 3557187603) (lf 139646433312820) (lf 3557187603) (lf 3557187603)) (node (lf 1630359) (lf 1130525561388253192) (lf 1630359) (lf 1630359)) (node (lf 3195149) (lf 720658412878348296) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929301) (lf 1144037460855996440) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956091) (lf 9371846811632964010042) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 1130494776001740822) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 666609717644263436) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 1035937872303685672) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 116561924390984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676909) (lf 1130496975964553252) (lf 15906676909) (lf 15906676909)) (node (lf 83572212269080) (lf 936836693490270230) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 7231916392896497319958) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 14630600744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 1026943873765376072) (lf 1646665) (lf 1646665)) (node (lf 17248690353) (lf 1130496976098770982) (lf 17248690353) (lf 17248690353))) (node (node (lf 221195) (lf 136353669906443) (lf 828753601907441700) (lf 221195)) (node (lf 97318390243469) (lf 1116992771199516724) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1117018066946818148) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 1103496271069052996) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 819738699360550936) (lf 936856481612562500) (lf 1812127763)) (node (lf 105015777091751) (lf 8412616117599299239990) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295834777) (lf 134702523580428) (lf 14295834777) (lf 14295834777)) (node (lf 3293467) (lf 6493992579054663139336) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 4295393320) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 123157785428026) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9003074083391570215076) (lf 137999447965722) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277151) (lf 101164465848332) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 1116992772475125814) (lf 8781541974282720559126) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 900814488306352172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 14228750442) (lf 13490512009) (lf 13490512009)) (node (lf 2007219) (lf 1130500274902138922) (lf 2007219) (lf 2007219))) (node (node (lf 139275) (lf 15033253899) (lf 7305703377987562766374) (lf 139275)) (node (lf 4228243499) (lf 1117002666804314164) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 1103463281693196296) (lf 14027432081) (lf 14027432081)) (node (lf 17249067257) (lf 1130517869235929162) (lf 17249067257) (lf 17249067257))) (node (node (lf 117108257235077) (lf 1026904284635594776) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297241) (lf 1117009268035223606) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 882806691161735176) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 123157516566568) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 109958276907072) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 134701181567012) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539307) (lf 936836693356052500) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074183301) (lf 14228185152) (lf 747687708834709540) (lf 11074183301)) (node (lf 26940786647049) (lf 116559775793196) (lf 26940786647049) (lf 26940786647049)) (node (lf 981896882577490058) (lf 126458468663398) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523817079) (lf 1103490772168654896) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 819738698689347608) (lf 101166479114282) (lf 1302667)) (node (lf 1450033) (lf 14630600756) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 138001058430984) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 6272523563778688778248) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 123159530635288) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911276715) (lf 119859250200634) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587343) (lf 1130512368053829652) (lf 17114587343) (lf 17114587343)) (node (lf 3522871) (lf 720657313635139596) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 14227603496) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 125359358771264) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282196222757367775272) (lf 138002266587210) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506553) (lf 8191246162823429537812) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926016521) (lf 1117002667811340360) (lf 111063023747146) (lf 40134926016521)) (node (lf 837765199746654346) (lf 1026940573351444524) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 139652204839018) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 138003608961118) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 954857689203441688) (lf 891820490707484740) (lf 5436219409)) (node (lf 12282388627) (lf 1008908583326662710) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 1130534357481406472) (lf 14966907031) (lf 14966907031)) (node (lf 3211535) (lf 675614717875765256) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 1143997876692402200) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705591) (lf 112162669150266) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 138001058545686) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 6272568601973985820684) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 14228750376) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1035940077903855688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324303) (lf 138001058660388) (lf 69826438324303) (lf 69826438324303)) (node (lf 102263641554984) (lf 828752501456273430) (lf 102263641554984) (lf 102263641554984)))))) (node (node (node (node (node (lf 155653) (lf 15033491496) (lf 8781388851895389683734) (lf 155653)) (node (lf 12013887651) (lf 136353133035560) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1026937276695609416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 1130512369127571492) (lf 16040911055) (lf 16040911055))) (node (node (lf 79791760605869319544422404) (lf 15034056843) (lf 891817190561988670) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 1035951071141085228) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 136354476015736) (lf 7449731143) (lf 7449731143)) (node (lf 17249018041) (lf 1130511271360757822) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805715081) (lf 83567179104280) (lf 111063023288394) (lf 10805715081)) (node (lf 169328347856916) (lf 9371783759039157452854) (lf 169328347856916) (lf 169328347856916)) (node (lf 1745049) (lf 1130488178260787212) (lf 1745049) (lf 1745049)) (node (lf 3162391) (lf 765699906710355976) (lf 3162391) (lf 3162391))) (node (node (lf 12416393367) (lf 94562295316520) (lf 12416393367) (lf 12416393367)) (node (lf 96114251527134608856825886) (lf 1035944475010842682) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 1130512368188047382) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7674521151578461880332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 15033491508) (lf 8781442895090918227990) (lf 1204359)) (node (lf 125355869642914) (lf 139653010145320) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 8486529204579442917448) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753461969072) (lf 1130511269750145062) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1400971) (lf 126458468065382) (lf 8781442902787499622436) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1144016568389681204) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 184723389923344) (lf 136354475212906) (lf 184723389923344) (lf 184723389923344)) (node (lf 69826438225983) (lf 1103512763743715396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 7379535382582227583000) (lf 8781587036667273412678) (lf 14161191059)) (node (lf 105015642841255) (lf 116561924243510) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711753881) (lf 1103490769752735756) (lf 16711753881) (lf 16711753881)) (node (lf 3162407) (lf 828753600028393480) (lf 3162407) (lf 3162407))) (node (node (lf 120409073901723) (lf 125351036878888) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 9371972912422530613306) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 1130500273828397082) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 6051207677487115059220) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 119859250782266) (lf 936831192845123606) (lf 2483134469)) (node (lf 819750800901554310) (lf 1116987273641361452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 136354073247864) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056419) (lf 1103490771766001706) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 125351439925259) (lf 909828290939273254) (lf 385035)) (node (lf 11879702699) (lf 126457528238132) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 134700912934920) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105569) (lf 1130525566220091472) (lf 2105569) (lf 2105569))) (node (node (lf 116558232961156) (lf 954873082366459928) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475160) (lf 1026943872557416502) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862875) (lf 137999447916564) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211569) (lf 1071957875511640072) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 102258876825640) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 139651667968064) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 138000119103530) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342703) (lf 747678908983590932) (lf 3342703) (lf 3342703)))) (node (node (node (lf 73735) (lf 126452897726528) (lf 101166211137574) (lf 73735)) (node (lf 10920940892388331913224) (lf 116561924161580) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724033677) (lf 126458871316582) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 134701986414640) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 116558433419288) (lf 855785096081817648) (lf 1695879)) (node (lf 11215908654132681310224) (lf 15033253940) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1827027) (lf 1103490769484300296) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 828743704423596040) (lf 3178761) (lf 3178761))) (node (node (lf 10671546515) (lf 1144030863786229784) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 1116994970222854202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025113761) (lf 134700107366420) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 828743704692031500) (lf 3244351) (lf 3244351))) (node (node (lf 1008894837821472912) (lf 7114063912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 125351439925312) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630363545428901930) (lf 16442982504) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359103) (lf 1071938082557460500) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 136347495235595) (lf 8781397859094644441110) (lf 155659)) (node (lf 55528088969251) (lf 126458065109032) (lf 55528088969251) (lf 55528088969251)) (node (lf 113812943986883) (lf 1144030867007455304) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203773452495) (lf 1130517866685792292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7379382255801213173892) (lf 15034122375) (lf 909835987118014534) (lf 7379382255801213173892)) (node (lf 1351104630041640972) (lf 9150611975841031946284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 1144039664308437092) (lf 14966989007) (lf 14966989007)) (node (lf 2056379) (lf 1130517868430622782) (lf 2056379) (lf 2056379))) (node (node (lf 14027071633) (lf 123155503284248) (lf 130854232637544) (lf 14027071633)) (node (lf 34638307581975) (lf 1026920777310011446) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040009) (lf 1130493675819008012) (lf 2040009) (lf 2040009)) (node (lf 3293463) (lf 882793497022201864) (lf 3293463) (lf 3293463))) (node (node (lf 10268876937) (lf 123156845396008) (lf 10268876937) (lf 10268876937)) (node (lf 105015911309471) (lf 123159933567034) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603336999258325028) (lf 1103503964563554326) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 101165808320524) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 136347495333899) (lf 7453367393773962166294) (lf 1335435)) (node (lf 125355869642884) (lf 1144039658134208552) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 9371981927318366765128) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 1130517866820010022) (lf 811059) (lf 811059))) (node (node (lf 95117487743109) (lf 139652607492103) (lf 7453376408669798318116) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 7114063924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 9371981942711529554020) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884026638398) (lf 1103496271203270726) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013756563) (lf 8486340027006813945880) (lf 1071971067906293840) (lf 12013756563)) (node (lf 135801968320663) (lf 1117004869988712502) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1103496267310956556) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 6494019600652427411464) (lf 3309863) (lf 3309863))) (node (node (lf 981886983952621706) (lf 139646432870440) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1597507) (lf 1144016568390074426) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1130511268944838682) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539301) (lf 7674521155976508391444) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 102261695397899) (lf 101165808435226) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 981884785868062764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 15034056810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859763) (lf 1130525563669954602) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 1117019160485757030) (lf 1071957877524906022) (lf 647215)) (node (lf 11745452199) (lf 126458065109044) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1103473177297993736) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 138003608305758) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 8486403077401597247512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814629418) (lf 9150611981338590085174) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862863) (lf 1130496974890811412) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391797) (lf 882780300735184904) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 123157785034792) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 14227947584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 16845832352) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424627) (lf 855785094202769428) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 116561655423048) (lf 93469226631210) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 123159530799148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 1035953272848695396) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130743) (lf 138001461477438) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 1035911484024356888) (lf 7674737344151785357360) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1144039658134208564) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 1103496267042521096) (lf 2023647) (lf 2023647)) (node (lf 3293449) (lf 7674512142180183867400) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 1117012564556840984) (lf 1253401) (lf 1253401)) (node (lf 12685099180) (lf 1008916280176607290) (lf 12685099180) (lf 12685099180)) (node (lf 1153045214564843680) (lf 134700913049622) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375425) (lf 7453151215494289850380) (lf 3375425) (lf 3375425))) (node (node (lf 123156108083344) (lf 116561654906920) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111747289221) (lf 136347495776320) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941709) (lf 1103473179177041956) (lf 1941709) (lf 1941709)) (node (lf 3539327) (lf 101165808402454) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548883) (lf 123156845395975) (lf 7453250300183650320406) (lf 548883)) (node (lf 55528894308389) (lf 15034171432) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 119860190068808) (lf 15503777987) (lf 15503777987)) (node (lf 17248936113) (lf 137999715991588) (lf 17248936113) (lf 17248936113))) (node (node (lf 900803498022609028) (lf 126458065109003) (lf 114359947558992) (lf 900803498022609028)) (node (lf 103915460059301) (lf 123157516566580) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 1144050659424714872) (lf 16040714443) (lf 16040714443)) (node (lf 2105589) (lf 1130534361105285182) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 1116976278525083672) (lf 7674737355146901635140) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 918844287360761910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950549) (lf 1130496974353940492) (lf 16711950549) (lf 16711950549)) (node (lf 3195163) (lf 87970057879560) (lf 3195163) (lf 3195163))) (node (node (lf 12416458905) (lf 1144008871808172072) (lf 12416458905) (lf 12416458905)) (node (lf 140200551833775) (lf 1144034164602814522) (lf 140200551833775) (lf 140200551833775)) (node (lf 1099008066820260036) (lf 1103512760656707606) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342675) (lf 7305676342096147333132) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597603) (lf 900819990092513334) (lf 7674737329858134196246) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1144050653250650152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 15034122444) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 1103512761730449446) (lf 2056437) (lf 2056437))) (node (node (lf 774698310208405636) (lf 125359358771211) (lf 1071946878650482724) (lf 774698310208405636)) (node (lf 4228259887) (lf 123158724673588) (lf 4228259887) (lf 4228259887)) (node (lf 14027432137) (lf 1144050653250650218) (lf 14027432137) (lf 14027432137)) (node (lf 9445881521099734106302) (lf 138001997692998) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3556941843) (lf 116558433615896) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 1026937275487649846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 134699570495500) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522857) (lf 792708308187611144) (lf 3522857) (lf 3522857))) (node (node (lf 221205) (lf 112162400288808) (lf 221205) (lf 221205)) (node (lf 5033746499) (lf 123158724673600) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 1130525562596212762) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391851) (lf 101165808386068) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 1144016569262653498) (lf 765696606027989018) (lf 10000375941)) (node (lf 26940786663433) (lf 981886984891351084) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 1144040762880540774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 138001058758704) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 1144050654123114616) (lf 8781587019075087368230) (lf 1302673)) (node (lf 16040452263) (lf 15034171444) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 1103478674856214536) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856673923078) (lf 119860458881048) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105016045559963) (lf 9372062982216054931510) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070879) (lf 1103486372243030036) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 1071931485487693832) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 1116994970222805032) (lf 14966579355) (lf 14966579355)) (node (lf 11953940559313576148996) (lf 125358956118080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 138001863934020) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424633) (lf 7305793440084505690132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 1026930675263766600) (lf 104465953980478) (lf 1122313)) (node (lf 102816082649251) (lf 1117009267364134956) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 126458065141862) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 134704134553680) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 774702702281457688) (lf 891817192172601406) (lf 5435957261)) (node (lf 3959873587) (lf 7379535399074901999670) (lf 3959873587) (lf 3959873587)) (node (lf 2023575) (lf 134699302060040) (lf 2023575) (lf 2023575)) (node (lf 3244301) (lf 828744803935240200) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 1026904285038542872) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211759) (lf 119860459159610) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 1130496975025029142) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 109958276907048) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 119860459274312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906480301) (lf 1103478676735262756) (lf 15906480301) (lf 15906480301)) (node (lf 116558434197528) (lf 87970997403670) (lf 116558434197528) (lf 116558434197528))))) (node (node (node (node (lf 1138821) (lf 4295393291) (lf 7305703369191469744150) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 139652607492136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 1035951073020133448) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753462198480) (lf 1130500274633703462) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 352267) (lf 139652204912766) (lf 747687705076613156) (lf 352267)) (node (lf 103915728511117) (lf 116560715268148) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297862) (lf 1144039664711090276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007229) (lf 1130517868833275972) (lf 2007229) (lf 2007229))) (node (node (lf 3422773267) (lf 954863186761662488) (lf 7674755370644922777670) (lf 3422773267)) (node (lf 105015777091735) (lf 8486403093894271664182) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711852185) (lf 138001058463756) (lf 16711852185) (lf 16711852185)) (node (lf 3490077) (lf 828752500516749320) (lf 3490077) (lf 3490077))) (node (node (lf 3959676955) (lf 109955995041832) (lf 3959676955) (lf 3959676955)) (node (lf 1144019321196298398) (lf 1117015865373425722) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1099008066820014244) (lf 1103472078994309146) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293535) (lf 7453376395475658784780) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1409359877) (lf 102258876825611) (lf 7674755344256643710998) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 112161729183788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 136353670594680) (lf 14027399365) (lf 14027399365)) (node (lf 2056439) (lf 134702523826218) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 136354475335800) (lf 792724800862027814) (lf 253969)) (node (lf 7449468971) (lf 1144024264971190324) (lf 7449468971) (lf 7449468971)) (node (lf 15101206729) (lf 1130484879457419272) (lf 15101206729) (lf 15101206729)) (node (lf 2105599) (lf 1130525565817438282) (lf 2105599) (lf 2105599))) (node (node (lf 83572884127876) (lf 83569997774872) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416630936) (lf 1144030865799495734) (lf 12416630936) (lf 12416630936)) (node (lf 192420910841886) (lf 1103464382010146836) (lf 192420910841886) (lf 192420910841886)) (node (lf 3309867) (lf 891813890416492552) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1117002666804314176) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 137999716450340) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162479) (lf 87970863185940) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221666949) (lf 14630256651) (lf 101166076919844) (lf 13221666949)) (node (lf 57727649128485) (lf 1026915279751872556) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 14631469162) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 1130512369932877872) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 837753097467265048) (lf 7453376411968333201450) (lf 1433739)) (node (lf 35737416605737) (lf 136354072559668) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916741) (lf 1103486371437723656) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 6493884492663606050824) (lf 3449251) (lf 3449251))) (node (node (lf 10268893331) (lf 1026937273474383896) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276699) (lf 123157785083962) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587295) (lf 1130514567077117972) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 6051198665889813790732) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104918) (lf 14630256680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 15033253952) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196222757233557544) (lf 134704134357072) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3539321) (lf 891794097059708948) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926082057) (lf 1117002668079775816) (lf 114361558630480) (lf 40134926082057)) (node (lf 837764100167843978) (lf 1035947772606201900) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1144050659022061688) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 16443179112) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9731940489) (lf 981879286967664664) (lf 107764488405060) (lf 9731940489)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568218308758) (lf 1103463281961631756) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244303) (lf 720660611901636616) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349911) (lf 9372062965723380514840) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705583) (lf 1144026468021420090) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1103486372377247766) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 6493929530858903093260) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 14631403560) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1117004871196672072) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503516619794991923246) (lf 1103486373316771876) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060220968) (lf 7305649325995941199894) (lf 9060220968) (lf 9060220968)))))) (node (node (node (node (node (lf 286725) (lf 126452897726504) (lf 6494001593950499291158) (lf 286725)) (node (lf 15235113123) (lf 14631469096) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 1035944475950366792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911023) (lf 1103492970386636836) (lf 16040911023) (lf 16040911023))) (node (node (lf 79791760605869320014209030) (lf 125358016593931) (lf 104464342908990) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 123156845903916) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 139653010899070) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 1103490773108179006) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456905) (lf 112160387006488) (lf 114361558171728) (lf 11879456905)) (node (lf 169328347742228) (lf 900819985864589366) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843401) (lf 134700912967692) (lf 1843401) (lf 1843401)) (node (lf 3211543) (lf 792721504474628104) (lf 3211543) (lf 3211543))) (node (node (lf 101715631349909) (lf 900814488306286632) (lf 101715631349909) (lf 101715631349909)) (node (lf 96114251527134608588390430) (lf 116560715661370) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 57731139018789) (lf 1130514567211335702) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 8781325796003048243212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 15033524276) (lf 855785094336987158) (lf 1335431)) (node (lf 1026915284114751620) (lf 1035953265466703912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 9150611991234194735176) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753327751344) (lf 1103490771497566246) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1663115) (lf 14630600715) (lf 891813892295540772) (lf 1663115)) (node (lf 8707655931444491223180) (lf 14227603508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010252492816) (lf 139653010145386) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1720444884563640414) (lf 1130534361507938372) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 954865385784950808) (lf 8781650087062056714310) (lf 10403111059)) (node (lf 100617327796375) (lf 119860459126838) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867118911640) (lf 1130512367516958732) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3211559) (lf 7305658325498614562824) (lf 3211559) (lf 3211559))) (node (node (lf 120409073868947) (lf 126450682724392) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 1035930175990972474) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 134702523695130) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 6272568606372032331796) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 119859250815034) (lf 8781587010278994346006) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1144008871808237612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 139652608131198) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1130512369530224682) (lf 2056403) (lf 2056403))) (node (node (lf 385031) (lf 1117018059967332363) (lf 936849888703545382) (lf 385031)) (node (lf 11879702695) (lf 14631469108) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 137999447818248) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 134704133898320) (lf 3162371) (lf 3162371))) (node (node (lf 116558434312324) (lf 981894680130682904) (lf 116558434312324) (lf 116558434312324)) (node (lf 16644513944) (lf 123157516992566) (lf 16644513944) (lf 16644513944)) (node (lf 15101321423) (lf 1103472078591655956) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 855758702970912776) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 900822184887795752) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 14631469120) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 134701986873392) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 6494019607249497178132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 136348502523968) (lf 891803996422455334) (lf 188423)) (node (lf 1400875) (lf 119860459044908) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 15034122346) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114800375) (lf 138000521297968) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433759) (lf 119856968302616) (lf 891813893100847152) (lf 1433759)) (node (lf 11879702701) (lf 136354475212852) (lf 11879702701) (lf 11879702701)) (node (lf 1728711) (lf 1130512367248523272) (lf 1728711) (lf 1728711)) (node (lf 3211529) (lf 7231790284410349322248) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 123159933288472) (lf 12282159251) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 1144016568389730362) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821457) (lf 1103512760522489876) (lf 17248821457) (lf 17248821457)) (node (lf 3277119) (lf 7010429357724455305228) (lf 3277119) (lf 3277119))) (node (node (lf 123156108132504) (lf 136347495432232) (lf 123156108132504) (lf 123156108132504)) (node (lf 125908377215173) (lf 1117018059967332416) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 16845635688) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 747685509140365334) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 136348770959400) (lf 6494019608349008805910) (lf 286731)) (node (lf 55528894275619) (lf 14227947560) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893181639) (lf 123159933681736) (lf 13893181639) (lf 13893181639)) (node (lf 1144045712428351662) (lf 1103503965503078436) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 900799099506311300) (lf 15034122379) (lf 936857584882286662) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 9371972904725949218860) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 126458467795046) (lf 16040730831) (lf 16040730831)) (node (lf 2105595) (lf 1130525565012131902) (lf 2105595) (lf 2105595))) (node (node (lf 14027202705) (lf 1026904284635496472) (lf 7674737351848366751806) (lf 14027202705)) (node (lf 65424633159703) (lf 1035927976698970166) (lf 65424633159703) (lf 65424633159703)) (node (lf 1646745) (lf 1103473177566429196) (lf 1646745) (lf 1646745)) (node (lf 3326231) (lf 891800696276959240) (lf 3326231) (lf 3326231))) (node (node (lf 12416393365) (lf 1035922479140667432) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866551) (lf 1026940574290968634) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307497681061) (lf 1130525562327777302) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211601) (lf 891800696545394700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 136348770959412) (lf 7674728322658879438870) (lf 1597579)) (node (lf 1368103) (lf 1117019159478976552) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1117002666804592712) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 1130525563401519142) (lf 679987) (lf 679987))) (node (node (lf 112709673787525) (lf 139652607565950) (lf 7674737337554715590692) (lf 112709673787525)) (node (lf 1433647) (lf 112163608395828) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1117018059967381604) (lf 14027448521) (lf 14027448521)) (node (lf 140204310388959) (lf 1130517868967493702) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 837753100688637976) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1144026467752984630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1130517865075179532) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 828755799051681800) (lf 3326247) (lf 3326247))) (node (node (lf 981886983751221386) (lf 837769590141796392) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 9372062984415078187066) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1130512368456482842) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 675621314945531924) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 102263910383674) (lf 891800697484918810) (lf 10000343173)) (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 136354475901048) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 138000118644778) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1144040757645852683) (lf 7674737338654227218470) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 14227947572) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1130494775062216712) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 1130534363252768862) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 9150485864056349065240) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414164371814629402) (lf 9371972910223507357750) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862815) (lf 1130500273425743892) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424565) (lf 7674737322161552801800) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 1026922976333217832) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 136353669906496) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 134702926397502) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 891813891221798932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 116561655455816) (lf 101166882226224) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1026937274816561196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 125358553514084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783975) (lf 134703329247300) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 83569997578264) (lf 891809490222497840) (lf 1187857)) (node (lf 3691421747) (lf 1144040757645852724) (lf 3691421747) (lf 3691421747)) (node (lf 1826967) (lf 1130517864806744072) (lf 1826967) (lf 1826967)) (node (lf 3326217) (lf 8191020976244990836744) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 1144034162321113112) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 8412616119798322495546) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 137999447932950) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7674512144379207122956) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 123158724673576) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 139646433312832) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941677) (lf 1130494776941264932) (lf 1941677) (lf 1941677)) (node (lf 102263909990407) (lf 882793497961725974) (lf 102263909990407) (lf 102263909990407))))) (node (node (node (node (lf 548899) (lf 123156845395979) (lf 7674611229068567592982) (lf 548899)) (node (lf 55528894341157) (lf 125358956118056) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 1117012567778066504) (lf 15503843527) (lf 15503843527)) (node (lf 16040730801) (lf 1103512761596231716) (lf 16040730801) (lf 16040730801))) (node (node (lf 1138699) (lf 14228185194) (lf 122056528953438) (lf 1138699)) (node (lf 95119232770189) (lf 1026920777309929524) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1035953273654001764) (lf 14966972615) (lf 14966972615)) (node (lf 2105581) (lf 1103490773510832196) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 1143997876691959832) (lf 891820485338775620) (lf 1812111379)) (node (lf 101717107957927) (lf 954873084379725878) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239449) (lf 1103478675124649996) (lf 15101239449) (lf 15101239449)) (node (lf 3244315) (lf 6125057697579801018376) (lf 3244315) (lf 3244315))) (node (node (lf 12416393353) (lf 100059182432296) (lf 12416393353) (lf 12416393353)) (node (lf 140200551833759) (lf 1026943872825851962) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099008066820260004) (lf 1130534358420930582) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211615) (lf 855785093665898508) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7158066364012550996100) (lf 116560447463478) (lf 8191246163922941165590) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 819749693805723692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 125358554316900) (lf 14027399367) (lf 14027399367)) (node (lf 2007267) (lf 1130534359494672422) (lf 2007267) (lf 2007267))) (node (node (lf 918813498284261508) (lf 126458870685798) (lf 828755801064947750) (lf 918813498284261508)) (node (lf 7449485359) (lf 1026930672914726964) (lf 7449485359) (lf 7449485359)) (node (lf 15101206733) (lf 1103458883646619656) (lf 15101206733) (lf 15101206733)) (node (lf 9445881521099733975230) (lf 1103512763877933126) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3556974613) (lf 119856968499224) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651826838) (lf 1035944474742407222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 137998105378828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162411) (lf 8781442887394336833544) (lf 3162411) (lf 3162411))) (node (node (lf 221197) (lf 116560446799912) (lf 221197) (lf 221197)) (node (lf 5570650179) (lf 1026930672914726976) (lf 5570650179) (lf 5570650179)) (node (lf 131407143297191) (lf 137999044902938) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441003) (lf 891800697082265620) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 109960223064128) (lf 855785094605422618) (lf 11074117765)) (node (lf 57727649128487) (lf 1008908582655574060) (lf 57727649128487) (lf 57727649128487)) (node (lf 927853687049044106) (lf 15034171604) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 1130507971886301232) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 774702701744554008) (lf 1071947978162110502) (lf 1433745)) (node (lf 16040583343) (lf 125358956118068) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 1130500272620437512) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 720652915320127496) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 1117004867975446552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399648923) (lf 900822184887844922) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612367) (lf 1130507970007253012) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359031) (lf 5534689831825006821388) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 1144016568389681192) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 126458467762240) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139051561) (lf 134703463268422) (lf 57731139051561) (lf 57731139051561)) (node (lf 3449251) (lf 882786897804951572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666230281) (lf 1035937874518523976) (lf 107764488863812) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 1144030865128407084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1117019165653139558) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 138002669437008) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 6715389545532692463640) (lf 104465953521726) (lf 3288473609)) (node (lf 12550856883) (lf 954865387798216758) (lf 12550856883) (lf 12550856883)) (node (lf 14967005383) (lf 137997836943368) (lf 14967005383) (lf 14967005383)) (node (lf 3326221) (lf 7305586267904576503816) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462613) (lf 9150611964845915668504) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 123158994042938) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 720658413146783756) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 1117002666804314152) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 123158994157640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 1130500274499485732) (lf 1957999) (lf 1957999)) (node (lf 123155503964184) (lf 6272631657866327261206) (lf 123155503964184) (lf 123155503964184))))) (node (node (node (node (lf 1204357) (lf 109960223064116) (lf 7453277321781414592534) (lf 1204357)) (node (lf 125905692565667) (lf 125359358771240) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 123158724952136) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753462198448) (lf 134702523793446) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 614411) (lf 15034171531) (lf 8781397866791225835556) (lf 614411)) (node (lf 103915460010125) (lf 123157785034804) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 126458870448230) (lf 1712209) (lf 1712209)) (node (lf 1941693) (lf 1103503967650562116) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 819738702179123224) (lf 8191264204709729747014) (lf 10134659219)) (node (lf 101717107859607) (lf 900819988146356278) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950537) (lf 1103486371706159116) (lf 16711950537) (lf 16711950537)) (node (lf 3178789) (lf 738665112659066888) (lf 3178789) (lf 3178789))) (node (node (lf 10404224882845061103626) (lf 14227505192) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1144019321196232862) (lf 1144037463137697850) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7674737324360576057356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 102263910039610) (lf 8191264178321450680342) (lf 2483101701)) (node (lf 100617059360931) (lf 116559775694892) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455598217) (lf 139652205478014) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 138001058709546) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 136354475212811) (lf 855785095410728998) (lf 385041)) (node (lf 4228243495) (lf 14228750388) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1103464381204840456) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249067233) (lf 134703731245130) (lf 17249067233) (lf 17249067233))) (node (node (lf 954846693886673028) (lf 1116976278525181976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16644513974) (lf 123159933534262) (lf 16644513974) (lf 16644513974)) (node (lf 1576329145188204574) (lf 1103466581033435156) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3375405) (lf 909828288926007304) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 100062672109608) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1144024264971190336) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 134701315784742) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244399) (lf 6272631656766815633428) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221798021) (lf 14630871104) (lf 891802896910827556) (lf 13221798021)) (node (lf 57727112224777) (lf 981894681472860204) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 136354073313400) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 1130514568956166192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 83567179005976) (lf 7674737340853250474026) (lf 1695883)) (node (lf 35737416572945) (lf 139652607492148) (lf 35737416572945) (lf 35737416572945)) (node (lf 117112149942421) (lf 1130507969201946632) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 828739306377019400) (lf 3514795) (lf 3514795))) (node (node (lf 100615985504407) (lf 1035944472729141272) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911211163) (lf 1026922976333267002) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161129118) (lf 1103496267847827476) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391803) (lf 6124985642184786214924) (lf 3391803) (lf 3391803))) (node (node (lf 123705863954585) (lf 15032909864) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182403) (lf 136354475212864) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 138002669240400) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 909808495569223700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79790579942186610048679940) (lf 1144024265575612488) (lf 122058140024926) (lf 79790579942186610048679940)) (node (lf 837765199679471754) (lf 119858311020588) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 125359359737956) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 16845832296) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715085) (lf 774702705905336344) (lf 936857586492899398) (lf 10805715085)) (node (lf 12550824083) (lf 8486340043499488362550) (lf 12550824083) (lf 12550824083)) (node (lf 1843413) (lf 1130484879725854732) (lf 1843413) (lf 1843413)) (node (lf 3260687) (lf 828747002958528520) (lf 3260687) (lf 3260687))) (node (node (lf 10805780631) (lf 94561490010152) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705567) (lf 119860996030522) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 1130507970141470742) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 828744804203675660) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 15034056744) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1144026468960944200) (lf 1630279) (lf 1630279)) (node (lf 13503584176538449985582) (lf 1130507971080994852) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 4295294987) (lf 7453223278585886048278) (lf 4295294987) (lf 4295294987)))))) (node (node (node (node (node (lf 548869) (lf 126450682626059) (lf 828753600967917590) (lf 548869)) (node (lf 8338730055520019054755) (lf 15034122280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 116561655185480) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 17114718415) (lf 1130514568150859812) (lf 17114718415) (lf 17114718415))) (node (node (lf 110510650499205) (lf 13691076619) (lf 891820489096872004) (lf 110510650499205)) (node (lf 26941055082509) (lf 1117015864433901612) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1035953273251348580) (lf 14027448523) (lf 14027448523)) (node (lf 2089211) (lf 1130512370872401982) (lf 2089211) (lf 2089211))) (node (node (lf 14026940553) (lf 116558433517592) (lf 1071971072872398928) (lf 14026940553)) (node (lf 1499191) (lf 119858981765174) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 137999447851020) (lf 2040033) (lf 2040033)) (node (lf 3227927) (lf 101165808287752) (lf 3227927) (lf 3227927))) (node (node (lf 10805780629) (lf 116559775629352) (lf 10805780629) (lf 10805780629)) (node (lf 96114251522628260181950494) (lf 1117009268303659066) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603338648727339076) (lf 1103496267982045206) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 738678309214519308) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 125351036878859) (lf 936849887629803542) (lf 1597575)) (node (lf 125355399856260) (lf 125351439925288) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874309) (lf 9371972920119112007752) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 1130512369261789222) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 14630871146) (lf 101166076461092) (lf 1155085)) (node (lf 8707709976289488486540) (lf 15032909876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 1144050659827368056) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640382) (lf 1103492972668338246) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 981886983549173784) (lf 1071965570348154950) (lf 12013723795)) (node (lf 105015642742935) (lf 123158994010166) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1103492968776024076) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 747672311913824264) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 7113965608) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475369022) (lf 9371981919621785370682) (lf 21475369022) (lf 21475369022)) (node (lf 108203214782563847118798918) (lf 138001058578458) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424613) (lf 6493929535256949604372) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 123157785698362) (lf 1071939182069088278) (lf 2483200005)) (node (lf 1035927981061849222) (lf 819749694476828716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1486230763019452426) (lf 125359359623268) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2056371) (lf 1130514568553513002) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 1144039658134208523) (lf 999900283486847014) (lf 385055)) (node (lf 12819243183) (lf 15034122292) (lf 12819243183) (lf 12819243183)) (node (lf 185823035670546) (lf 1103472077786349576) (lf 185823035670546) (lf 185823035670546)) (node (lf 3187075) (lf 138002668781648) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 1008916277894905880) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1117015865104990262) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 1103473178103300116) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 7305793433487435923464) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 116560715268136) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 15034122304) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 138000521756720) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359091) (lf 765693307493105684) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 136348770959424) (lf 91270203375654) (lf 319495)) (node (lf 58827831877675) (lf 123158993928236) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697860) (lf 136354475966584) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130791) (lf 1130534360165761072) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 123155503185944) (lf 101166881767472) (lf 1695903)) (node (lf 11879686289) (lf 139653010145332) (lf 11879686289) (lf 11879686289)) (node (lf 1728663) (lf 1103492968507588616) (lf 1728663) (lf 1728663)) (node (lf 3227913) (lf 7305577260705321746440) (lf 3227913) (lf 3227913))) (node (node (lf 12282224791) (lf 1026940572009267224) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 954873084648161338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101206689) (lf 1130534358286712852) (lf 15101206689) (lf 15101206689)) (node (lf 3309887) (lf 7231790286609372577804) (lf 3309887) (lf 3309887))) (node (node (lf 123156108132496) (lf 139646432968744) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907571875973) (lf 1144039658134208576) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164155175485482) (lf 134706147623022) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408255) (lf 765699907649880086) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 837764098019508268) (lf 828755799991205910) (lf 548875)) (node (lf 29140078370853) (lf 136353669906472) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 1026940575230492744) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960177) (lf 1130525563267301412) (lf 16040960177) (lf 16040960177))) (node (node (lf 900803497552822404) (lf 125358553751652) (lf 108862389420102) (lf 900803497552822404)) (node (lf 97318390292645) (lf 100059853537332) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1144040763820064870) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 134702925938750) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252833928) (lf 1035911484024455192) (lf 891817186803892286) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 100062672191542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2039961) (lf 1130494775330652172) (lf 2039961) (lf 2039961)) (node (lf 3490073) (lf 909815094786473992) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349897) (lf 94565113888808) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551866543) (lf 1035947773545726010) (lf 140200551866543) (lf 140200551866543)) (node (lf 125909316706469) (lf 134700241584150) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 87970326315020) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 837769595577647158) (lf 8781532967083465801750) (lf 1335443)) (node (lf 56628540153895) (lf 1144040757645852712) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614661) (lf 9372062992111659581512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 134701315325990) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552868493) (lf 139652607598718) (lf 8781541981979301953572) (lf 112711552868493)) (node (lf 3288719403) (lf 116561654906932) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1144039658134257764) (lf 15101206735) (lf 15101206735)) (node (lf 140203773386943) (lf 1130525565549002822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 9371783742546483036184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 119860995997750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 1103503963892465676) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408169) (lf 828759097586614280) (lf 3408169) (lf 3408169))) (node (node (lf 8043618172539877081226) (lf 100059853537320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 116561654906944) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1130514567479771162) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309929) (lf 738678309751390228) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 1116994970222805003) (lf 87971265839130) (lf 11074084997)) (node (lf 22542605918217) (lf 7379535393577343860780) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 139653010784382) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 1130534359763107882) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 136347495776267) (lf 891803992664358950) (lf 1187979)) (node (lf 16040452267) (lf 136353669906484) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1103475376321282056) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 134706147213416) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923090) (lf 9371846792941266337816) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1414162721943142426) (lf 9371981917422762115126) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070927) (lf 134702523645972) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 891787499989942280) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 1035930175722176552) (lf 10671579287) (lf 10671579287)) (node (lf 55530236715075) (lf 139652204838976) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273269289) (lf 138001461280830) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375481) (lf 936849887495585812) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1368199) (lf 119860190339144) (lf 891809493980594224) (lf 1368199)) (node (lf 102816082665643) (lf 1035944474071318572) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027648652) (lf 1117018066141511780) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2089207) (lf 134703463465030) (lf 2089207) (lf 2089207))) (node (node (lf 1140957193) (lf 1116976278524985368) (lf 8781541988576371720240) (lf 1140957193)) (node (lf 3959857203) (lf 136347495776308) (lf 3959857203) (lf 3959857203)) (node (lf 2023623) (lf 1103503963624030216) (lf 2023623) (lf 2023623)) (node (lf 3178765) (lf 666607518621007880) (lf 3178765) (lf 3178765))) (node (node (lf 153933305774088) (lf 1117015863091724312) (lf 153933305774088) (lf 153933305774088)) (node (lf 35738356244535) (lf 9150485882748046737466) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1130493676490096662) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 8191020978444014092300) (lf 3440961) (lf 3440961))) (node (node (lf 2617548835) (lf 1026930672914726952) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1144050653250650176) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 1103475378200330276) (lf 15906676941) (lf 15906676941)) (node (lf 83566373568519) (lf 891800697216483350) (lf 83566373568519) (lf 83566373568519))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328989228) (lf 8781415873493153955862) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 126458467762216) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 1144034165542338632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906513073) (lf 1130534359360454692) (lf 15906513073) (lf 15906513073))) (node (node (lf 106507) (lf 136353670029432) (lf 6494001601647080685604) (lf 106507)) (node (lf 103915728511141) (lf 100062672109620) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 125359358820452) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 1130512371275055172) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 6863008534118911098904) (lf 8781541999571487998020) (lf 5570207763)) (node (lf 101717107957911) (lf 1008916279908171830) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711852233) (lf 1130500272888872972) (lf 16711852233) (lf 16711852233)) (node (lf 3277083) (lf 6272631650169745866760) (lf 3277083) (lf 3277083))) (node (node (lf 6789122479188201341064) (lf 102258474123304) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 860289795624386718) (lf 1035951072080609338) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099004218327990436) (lf 134700913082394) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244383) (lf 891813890684928012) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1089541) (lf 119858982379574) (lf 891795196571336726) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 94562295382060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 126458065944678) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007251) (lf 1103478677137915946) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 126458870415371) (lf 828759099599880230) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1035937872303685684) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1130480481410842632) (lf 123709085556881) (lf 123709085556881)) (node (lf 9408965512754617893054) (lf 1130534361642156102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108257235091) (lf 123155503382552) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 116560447225910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1103512759985618956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 855785093397463048) (lf 3195179) (lf 3195179))) (node (node (lf 156132396138508) (lf 119858981683240) (lf 156132396138508) (lf 156132396138508)) (node (lf 6644392003) (lf 1035937872303685696) (lf 6644392003) (lf 6644392003)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 909815095591780372) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 13690732555) (lf 101165405372442) (lf 13221601413)) (node (lf 57727112241161) (lf 9371783753541599313964) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300426) (lf 125358957035620) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023543) (lf 1130511270421233712) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 83566373699608) (lf 891813892698193962) (lf 1695889)) (node (lf 8781505959783715651750) (lf 126458467762228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 134702523547656) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 6051162634893771505672) (lf 3326211) (lf 3326211))) (node (node (lf 87421443301523) (lf 119860995751960) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916399583387) (lf 116560715317306) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699612319) (lf 1103489670777962516) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424567) (lf 5682263784414951669772) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 109955995140136) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 139652607492160) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500509225) (lf 138001998151750) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473785) (lf 7674737328758622568468) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40133852274697) (lf 109960223342664) (lf 108864000491590) (lf 40133852274697)) (node (lf 783720904639398026) (lf 123159933452332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 136353669906538) (lf 6376005711) (lf 6376005711)) (node (lf 2023607) (lf 134705074077790) (lf 2023607) (lf 2023607))) (node (node (lf 5435957257) (lf 774702703086764056) (lf 1071961177267748926) (lf 5435957257)) (node (lf 12282388643) (lf 981886985562439734) (lf 12282388643) (lf 12282388643)) (node (lf 16577716423) (lf 1103512759717183496) (lf 16577716423) (lf 16577716423)) (node (lf 3162383) (lf 7674521149379438624776) (lf 3162383) (lf 3162383))) (node (node (lf 10268893333) (lf 9371972893730832941080) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956063) (lf 1035940076964331578) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504023779) (lf 134702523662358) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 6051207673089068548108) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 1144024264971190312) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 1026932878649098312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 134702523777060) (lf 69826438324327) (lf 69826438324327)) (node (lf 100059182333963) (lf 6493992586751244533782) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 1335429) (lf 14228185140) (lf 7674638250666331865110) (lf 1335429)) (node (lf 125905692565637) (lf 126458870415400) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1117015866312949832) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857723101360) (lf 138001058676774) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1155211) (lf 125358956118027) (lf 828759099465662500) (lf 1155211)) (node (lf 130303739076749) (lf 1026922976333217844) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252492816) (lf 1117019166458445926) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1153058959936815292) (lf 1130525565414785092) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10403094675) (lf 9371765728147973521432) (lf 8781560015069509140550) (lf 10403094675)) (node (lf 135802102669479) (lf 9150485880549023481910) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101141145) (lf 1130507969470382092) (lf 15101141145) (lf 15101141145)) (node (lf 3195173) (lf 8781388844198808289288) (lf 3195173) (lf 3195173))) (node (node (lf 102815008776339) (lf 14630158376) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019320927797406) (lf 1026922976736215098) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61029942616135) (lf 1130494776270176282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342687) (lf 8781541968785162420236) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 900822189115768890) (lf 909809595080851478) (lf 4630585349)) (node (lf 127005875298467) (lf 119858310578220) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 15034171596) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 1130507971483648042) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 139653010145291) (lf 882806693175001126) (lf 647185)) (node (lf 7449468967) (lf 14631403572) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 1130485978969063432) (lf 14027399313) (lf 14027399313)) (node (lf 2105593) (lf 138002266128458) (lf 2105593) (lf 2105593))) (node (node (lf 116558434312338) (lf 1143997876692058136) (lf 116558434312338) (lf 116558434312338)) (node (lf 136351858475160) (lf 1035947773277290550) (lf 136351858475160) (lf 136351858475160)) (node (lf 1576329145188204574) (lf 1130488178797658132) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3522861) (lf 936849886690279432) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 1116992771199516712) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 14228750400) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 137999850668070) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3285391) (lf 6493992585651732906004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 15032909835) (lf 90170691747876) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 1008916279237083180) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 139652608196734) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 1130517867491098672) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 900803493189976088) (lf 8781541985277836836906) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 125359358771252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295802005) (lf 1103489669972656136) (lf 14295802005) (lf 14295802005)) (node (lf 3547567) (lf 720657313366704136) (lf 3547567) (lf 3547567))) (node (node (lf 10671562903) (lf 116558433959960) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029098) (lf 1035930175722225722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321425) (lf 1130517865612050452) (lf 15101321425) (lf 15101321425)) (node (lf 3440955) (lf 6272559594774731063308) (lf 3440955) (lf 3440955))) (node (node (lf 123705863905425) (lf 125351036977192) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747322053) (lf 139653010145344) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098570) (lf 134705073881182) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 936830093333495828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 14228750475) (lf 12349341800) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1144034163663290412) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 126458871365734) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 138004682702958) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456909) (lf 9150359763266782461976) (lf 108864000032838) (lf 11879456909)) (node (lf 837769598262853778) (lf 837769593363054646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745097) (lf 1103464381473275916) (lf 1745097) (lf 1745097)) (node (lf 3293455) (lf 738678308946083848) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462601) (lf 819749693805658152) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672815) (lf 123159530913850) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 1103489670912180246) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7305586270103599759372) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 125358016593960) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 119860996145224) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503584176538181550126) (lf 1103489671851704356) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 109960223064104) (lf 7674584207470803320854) (lf 109960223064104) (lf 109960223064104)))))))
set_option maxRecDepth 524288 in
private def p42093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a340858620902f029440b85dd1ce149d68fc8da6a4e71bc43a1c7df0e85394e9058e52a4cf0294929c48701d529f6168806f14fa07d4929926724e3072c6e55269a4d20332937c7cd0e0d49b6383926b8f9a1bea934c6fd22da052a933c2d12481499606686fb0d9e1c1c0aa47478daa1d1a931d1490c4149869308db3038635a2930c1bb037e363292fc0070805002615a868905be47c43a0800900ca01a43638d731b061cd48bf826b0bba361292ec09901363682927c0f901ea33b253ec2d10d161a1c53e839ca48b36840dd8d72a3d7027c8f547038fba1c0a53ed2450d221a3c168809f24860a8c03780d3039636ec53e82430632493c92dc04b016529f60e58a7d1b8d49662ee8a18a4430194910525780fa494606691eda3da1b8a53ed14b05a2027c921924524a2072c0ea81d90372039c348868f054601bc140925324ae027c34480f914fa37749048dd8a4af0aec04d92570e821b1c37b8d791cf2019424280cca4af0aec170525585a201bc929c31904854946168806f04860c6471e5245803e491238bc7bf0e2d29f634485dd14f94916348868f05a2027c92182a3248a02ca927ce5304b23362922c68b0d0e034c1ce49cf8d161a1c13389d50bee273a4c7c687131e264c2fb898ca4871a2c0fe827ca44f1674204520b8d161a1c18c8398a3870b341ce514ba296490c733514ba386452c348868f05b20a8c1669226a3970ac4033868b0d0e033437d86cf07321c9c1838232a387482c8e191f91b6e49148a582951c9e39fc8fd8d950376472a906d20d0e45470e922914b0532399c02a91c31c6a094c67c8e7f22b237a28e1c06f05a207d48e18242a49b06ec0a5524b85a20cca924c7dd0e45491e0358088a48b452c91e9243a45a37a2920c68b0d0e0e7291fc7df0e2548f6348868f0d160a9c15580a3059a48da91dc68b0d0e475291cc2ab246f07dc13e52358fba1de2919c0cd0df61b3c3be8400a4630334389922f8fbe1be2916c1cb24571a2c3439229858e0e728f2c6470c7601b4037833323c9452e8a592279bd2489634586872447072c1ce52218232487e06686fb0d9e4876383814ca43707448e3514ba29608ac72780d501b60b1c73382810506385c69c921980aa02ca08ec11d02d1485e0c48088a42b1c24909c7bf0e5148460a5807d241f1c0c906c7dd0dc5452e905868b0d0e0e74902914b05a20b1c71a8e67049a088c70b520b839637a2115c68b014608aa904c45f08ad472e90481110232472a8b3c0a522cd4826032868b0d0e0e641ce8307055a0b440aa8e350e1607cc11992078daa1caa902c6891311480e8bf84faa403063c8ffc04b01111ece3f087b2a3fb1cac06686d50dfd47ce345868923e508ae16682788447088c00f822aa3f71a2c343831b073147e6345868923ef02840d551f583e608ca8f9c125035d47c616f91ef819a1d048f6c7dd0ded47ae02980b2a3d31a24240847d23cf3adc8bf8ec0a3cb1a2c34380df01c20e828a5d14b0735478e8ef8e16a3c301bc16891df83ea090a8ebc06b23ad4776035808ea3b7137c0a051d980de0b440fa8244a3af1a2c343808d23ab034c06a839ca3a71964353913d0cf5452e347868d0d12190c31985950b26452c30d843b14b9452e347868d0c3601748a58ed10c8618ec2128eb7229a470c2dd514ba29633e28e8c021239f00cc11051cd80a2452a8e5d1c71b6d47260818088a38f1a2c34491c5814206ba8e1c3191cfd0e6e345868707330e6c0728398a3831a2c34382d50c1a039c1ce47598d76180435946df8dbe1d628d3d1a70eb546fe0ff82010c9d46f60b08332a377196c2e5867aa373196435451a3a3461d6a8dbc7d1236b1f843a546db8fa61b6c3b783a4a367127431051b1a2d200d2370c6e10ed546be33086a886230e9c18891ad8ed61d563f28754a3571d341d386db0edd46a63f191a78fca1d228d2c5eb0d3d1f2e3e5862e8e1f1a1c33286b28dbb1b7438751a38fca1f3a8d0c10905d1467e345836106c60bec13b519da332193a8cdc7d50e99466601780310b01465e10282cf04ed46561668274a3270b2c13b51918bde0fa4233518f8d721a128c6c66106ea0c3a8c5c01d00620fca8c4c1f903ee45d28c3c36122ea028c0fb82cd04ed0a4e0fb829304e9461627c84f5025d460e035810501114606090813aa2ff029424783c108b545f64fc8c3b0ba630d28bdc13b005e089a8bcc2e122ef1c8c3ee874086cb1a2c1b48364a2eb1a2c1b2517381ae039c0f1517180e219cc20b516f8efe45b63df8708a2d703740718034a2d307e40fd864ea2cf124422d5165832614928b1c06b02160644220808aa2c3040c0e4915f82f207828aec61b0c4a0b248adc49901d54566081806b031e02228abc10300d6064421f808aa2ab061c29241eb81a2037c0f341e583d6034c0f2515381ca079a8a8c6870d162eaa8a7c06b020a02322b4c5690d3d451e05283bb228d45362448071085e0ee420b514b80d6041c21e808ca29307342b1848b0ab9451e22e848708a545161678278a28719f42c491418fa21e963f087a4a27f191431b85f30d3d12f62da912c895712ac25e80eaa27b1f3c89dc7e50fc544e609681a8a26f192431f85bf0b720b4c12151358bae1a02899c65d0cfd133e26684cf006944c633f8629060144be179836f069544b60fe82cb0495) (q (ReplayFast.packedGroup 6 0x4c40478cc100d6013c9709159258d2446989876e811f023c1cd86870d162a845788aab12220dc40b68da9063635a2047cda7068a4c240478cc0a61348041cd89a7261205b46b4831d261b367c12b8db4a6131a1c3458979125a24ec1b892dea4030e6c4d386870d1648046d38345011e33041278d9f24160c746d48d6902da4aee4bc892d06e224ea047c1310c6619140358caf09c2145c028808ea4030e6c4d386870d162a845788aab1b4e0dc46d483191b3e09446da51ed83fa0b2c13e518d959a32be09a895e9913107c6d54ad9858a090a398c74f0f8a1cc254bc63b0c8a28c60be84fa93c703348f6807e909b00740d6439b87362d44986476b858a477a3a4c2591b390e6e3a4839b1b521a24345884d03561d5e0e38dce8e931d5c3a48b0e8cfb196433e47498eae0bcc3a4820925762aaa3add2011c351d2617989a70ed60d343ad87e50e920c0410986330c861a3c2ca868919111dae3448ad88eaf269c31986430d0e1a3c34583990ed60bcc1a6875b0fca1d243ab8af1060208241098595195d1d5e179834d0ebe1f543ab89a72612463412a8e9092d31a244b4476b8d0e1a2c1cc89a7152e0bbc1a6875b0fca1d243b58301074a096c74849a78d1627444f1868714620dc41d389a70ed94c4e3ea87d2a6231bfc066530f9b5247cc6be49a78fc21d744d3530785de0c0a4d3c68b134e27428a8c27d1c7d2d463458b51260e4542986c68b16a22d82985cd9f1b52191c31d868b1ad20cdc1858aff16a31a1c5a8836f06f22fb25a8c68716a20dc45875309a3d61b861d286e10eb54c1e1ba8afea60b47d41ba82e2a6070bbc18053019d1211fc74952ff83a20e8297ec42b007e020297dc1c723f14be62b792f78b8a450a8f9c1cf23e549fe05086890d1649fa97ac0a10d121a2c01d8d5524ff047c0d651eb85e60de41a651cb81fa47aa4d3c34d05de269a3f1c7e50fc646e24c7c2d90c8618ec93f914b102e472c4c752f39b4217746d751cb85b249fc40b91cb1c3e095473e52f1820605e4044527f8d0e1a2c16a927f07394bbe27d92eb8d121a1c346868f2292189293fc2d5239618ec343864501ce07540ec860d25d649fa976c48d01d54af6240847d25794bae2da84faa48303ec92d521ba44a3662902c11f2435472e16c91cb24020b5491286872482039c0ea81d9240a1832973c1f504414b8e12f8de4a593097c6da52058c76191427d85b51b7d472e8e5819523964a9c16a922505b24b24035868d0d1e02240838624a3974b9c95382d5244a08ac9569205003a486c92e91caa59701b40ea92e2a40b08ac902921b24ba4a9c16a9225255a4b9c8e5cdc325960b5415880670d0e07cc8e584710c1a16748bc9282a40b00bc11092cd24094ba6345839ca5cf4a9c16a92250d121a1c34581b907420c6c8fb92a8a5cb121c31052e3863605a296fc2ef25754b2e12992dea5534aa46b652938b8645fc949522f819a48bc39b47358fba1cd2953c2d9254d342e9658d0b1a2546ce347868d23654b8607d8088a5bf095467a52dd8d12391c8bf8e44a5b7028c166868b04fa07b48e552d980ce47d411c85a51c894b5e3e68726a5ab046493252d39ae6352c66892d182da052a967c0f501e232da4c7c5bb131d4b36126825319914b2e14382831be14b2600e804b009a486c963cd071a8606c46cc52b182fe0222373c7cd0dcd4a963448ce922fe339293dc06704a64a92900d1fb102e49ec900868f0d1a1a243438d712562070c6df92631c5949ee34580950132026c6cf8e1903a249ea900c0ed01ea36fc666806b24014ac640b8d712562452c95f82b50d161a1c1cc92c5860e4992961c06502994b062ee8e28a57f1a2423f8483257b38a48bf8e26a4cb0194932520181ea03c466692011a1d4ac6088811925614aee18091a706994ae63f2875aa56f16842d28eb2a56b042c959c56703d14ac690d8d9ea55f1a24052917f08ae349422f8eaca55b03d466252ab860246dc33e52a9837636623a1c7370e860b82953c68f0d1a1872685c2811a154a9601d807ca54738a42d28ea88de31f7c37852a1a3de0b8294fc30723e94a763448d9f1b5e16948bf8daca5373ab427c8ec2a52f040490c46cf813a4a5c03384f91c961a2c34381bf019a1bec36783990e4e0c1c11c529780da03b407c80f501e2370c7248cd1252e344a365c09d00ce1be437d86cb0d9e1e1c3938235002a111a94cc7df0e6d4a5e0bc804b086e022a935d26b0e4d4a560339282a52738a4674928301ea45e2948c6f70fba1bba92fc0f1050e0b8292dc09f24b5482624392088db311fc2418ea88dab1e0c06686d90e011b1e391872b0d8e1b54371878124bd4a3e37d80cca51b033437b86fb0d8e1b3c371877d24bf497c040528b819a100c37d92898f9a1df2943c06700d2389a942c1ed04f94a0e0f98234a503169493e5209813e1a24904527f8d161a1c323863b06660e6293ec3b3081149ee8e382cd24f300bc13e52778d1211fc24192759cba45fc72d51f3814247ca53ed17f1d5d205e53e923d0456482c40b8e3c9ca71a243438479090a39248a48e4a902f482c40b8dca9a3736b48bf8dae902f394c8a58a7d241648f4168868b0d0e072c1d08307064e205c68d4d7980fa000c0a548179af201bc93a81bb0232019407882830576026c40b927701d611c493252778d1e) (ReplayFast.packedGroup 6 0x1a248bf845b1d0e0eac2408408876b039c07286870b3a183474985a11d210e8e04c81b900c61bfc36980cd01ea4ca41d180170eda0ed41db87c98fc21f2431749b3a2a204640dc806313664d9c11949b381ce039406c86890d1e1a2c15882b7057e395471f8e9304fa4b24019861508b611ac4d9521382324d7407280630d121a1c347868b244a0e64183921326720ac415b82bf1b8e370c6f492c90c2a27ee23589faa673018c08c81b926724d9e395879d0e160552909c1b901ce039406c86890d16116c019827d02aa370c38482b7242647d29b2ce8d244a378299bd35d028e191c31d836d066e4cda4d6c37113594d8e12b8de4a6c336cc0e68d98a66f0c2c99b535d828e0394323863b1b7e489419b8e2126ba4d7e34486870d164cdc1b7837517254d766df80e5028e489471086470c764d6e19b8b078d121a1c3458b0717ae0de45ac535984a64d5e12b8e64a6ab063409d535180c6093c01e807ca6971b9c3a2532981a6036401b8039007e347c9948e82a2a3039406c868b03da07cc8a8534389d23a1a994c4630169480e2ce860c9a7f393c6598e16936f18347334757936e071c0e991f301ce039434391c926a234fc3ab8485090247a49a1860c9a7f1a2431d8645013602749018e468eaf47240e38dc3038e47cc69f934b0eae4ca40e881b901ce039406f80d900c61a2434581ad005e00c4088845b02961c243df86fd0efe033415c82bb048a3a24749859d0b6a49f4743534b838e01cc95680ef2696371a9a9c2b9055e39529a5c1990736071c07b8ddd1a0e48249a58dd8a6a3071c0e98de08eaf071c0e987571bc14d3e07380e50d0e11ec23f8eaf1d9a4d362da860ca68b177475d47578eae26de4db81c71b7d4cee031803f085601fa95ec68925791d5e07380e501b21a24343868b0eae11f4242848123d218342da933b1d511d5e3ab91c9038e4d146e153478582393a9a2d3450efa1f3437d81990736071c0dc806300e6026c15c80cd255a03dc6e38ddd268e4d2e2ee86151bd14d26346868f268618726f8d1c923be37c29a2d345268d489e07380e501be03643448e8922fe116c74380330756489c1255347860e071c07380e501be036434482430066116c6ec5345a39206641cd81c7268a17746e151df81ca037c8ef51e3860e039406f91e2a68b071c07380e50d0e37a430680630b3a49f49a1c5b51bad4d0620f8402a67f1674122533d8d4617fa99dc45b006206b299cc0e501b21a2c8fa823324234a146e14d7980c635e43ce872b0466004400292109af3018c375870b1af14c8e24291e8a4d749ac11c49b7a6724c8c8f981d10c8e18ec11683370d1226da99cc257038e379299bc6890d0e1a2c5a0837115ed4cd66ec917f1bad4cce6598e4ca6631efc3b2532f9b8632cc6dd5323a6464ca2996c2571d214cae13f82e8a65347cc0e38d6ca64f4b2468053258d1211f42408d8522fe360a991c1c703a20c2c6e7475783a21d5a990ce55061635d298fcb5116c11cee3ce873aa63b1a2c6fa8e39246f028c91b531b8592183298ad3151b6d32ce0fb8cb2a62b0d24727530d88b63972985c1f7054d4b8e1618e18a5bf1da43c152c9813e1a2c1488278a5234a4406652bb80aa0a540fb8220a4ab1be406652438592186a8f6ce39069239528e4c0a317c5350e48883a899671a2c051828f04f52fb60fa925497d706c468f4b9f8dce1bca555c11902952a861a48268934f1a1c345874c8fa701bc3b5474d83a248a23a5c09b04d10e6e4d38aa10e9a023c97d839b25c6196433f87d10fa61f843ea874b0ede2aac1d286890d160dc45c84aab8d162d849818aaa95df180c321863b0d1a1a3c57741ab81421a2434582c505d2034c0d54af185b60ea2426c0a10d121a2c426474d8e9a023a577c5b90912186a550c08f15421d3697d874c95432bbc4d3825d04b21a2c33e87d30faa1dbc5cf8af115422aac5d4c37107492e7e97d808e95df023c97d839a92d31a44347868b05560aa4370c2c304f90e6e047839b00e625a43708d4306722bba370c74d073625a404780731a860ce44d3868b17d62ea41b886e095e3269c12e874d0cfa1f4c3ea876f0426096410486330c861a3c3458af1074a0dc42ca8b9e97c71a2c8f64af18c66190c347859517c51d361cd8969011e01cc6a18339134e1a1c3458bab17da2bc465982ef0e9a0c0412c825d07521dc434087730fb51d364d3839b011e01cc4b48d430d0e2fb419c8cb30ea61d343b987d50fb61dbc1d4825f0d011b8617792df069a09643704d43a3e6191c31d8197240a0cc23f3c7e70ebb1f843ae4969811e25a48f98d3f9ada05b493f8d42811f366495d808f1a7e490c660806b009a4722921d2431b464b244d352bb934e023c69f92431b464aec9648cc0a57706246d35243811e34fc921806b009a04140c58088a48733044d39243261a0e6c18e8da6a487269c98a92bb00ea05ac6d4806326160b146cc810905d209fc92181e0a6331e4498bc7690de9490e6b481c10c76191406c81cd248636cc6d0925d057213ec1cd83070d1245fc6d7847d019a1be437d87df0f9a1cdc383826b0022055298ad22d1b314aee0478d3f0736191c31d8da9257606340bb8330a5771a1c34592baa61303fc14c82e8811f023c6d381931b31486604f80ff05324862900d22d1b45023e6d392011b3a))) (q (ReplayFast.packedGroup 6 0x205c186875724ba06e403186870d16394c1c180cd00121bec6cc8dc30f9a0d245b28b610efa17746c8438388fe4ce2004c1cd0612205c8e4830d16a2394c3ab925d0372018c06686f70dfa1f743df87410eca002435193611c960d241c0830723be374c70740098eae0c248e4925d102e0c340dc8063019a1bf43df876503922d441c180091ae60d246b440098eae0c248e4925d102e0c340dc8063019a1bf43df876516a20e1418383830dee1f743a086e30392394c348868f001237c48ef803d04b20a8c16f807d1a1605b48e58d4a80131d5c18491c924ba06e41a4839b04ce477c3a480089ca71d5c18491c924ba06e40318de91c9e4c540e68ecd23d2033437b86fd0fba1efc3a087650702478c6e9c25905020b7a5a8c3092392205c186875724ba06e403192c516a236dc6f49315039207346ca8ecd023247a406686f90fbe1c4c0ce4b5180c61d5c184881723920c34962925d0372039c06c868916a2394c2ee9339019a1bec3e6877d1b224ca46d7917f08b636b4644c3ab077632242004d91a672039c06c80630d121a8c2fb8d91039a37648bf845b1bae0eac1dd8403083e374a6c8c0e701b2018c3448ebb22fe116c75783ab0776364299cc68913f6121499c53298d0e0d2434586891725295e1408a569ca749740dc8dc31ca607340668e4b0dfa1efc3cc932496a349740dc808f16a20c1c9948dc31ca6072496ad2d51ae54ca61a49328a673120c0e68a7ca66b45fc75d53298d121a2c5c852c5a39249740dc91778746373c6d48e931c7e3a340e493271afa033408c86f90fbe1e1c8bb92278bba11228bbc1b9264e033437d87cd0efa4b1491346d98db23adc23d8ec09b031bdc066430da6a60acc71f4309861207246df8309039245dc6f0830903921d5c1868d989a3749746d081f323f90ed6344847d0902346a186d3291b02039c0728687061a18342ce8309039206e4031868901320ed499b91fd08fa120499a533781ea03dc6e386151bb90ed607280d90d1607b40f983b4a6530c240e49362a64f1a2423e84811d1248468bf8e869b030c240e481d51b020af46e74d81861207246df430d861207541868bd797ae0afc1608e2097af38d415e8e92861b0c240e48de91b020c240ea91770eae1a245eb8e2d1d1a36cc1868e4b0692484423f848314fb29f475d5211861a392c0f987571b6602640dc80e701b2018c34480cd0df21bec3ef87cd0e6e1df413685dd1d7645fc22d8eaf07560eec2d28d91a6823a7a186c7571b6602640dc80e701ca037c06c80630d121a2c13e803303da07dc22d8e0f1d76093c01e847f23fa03342ce85a50dee3abc3ee830c97af360418481c9264e36449948dbf01ca48445eb8253049e4c72908c1c901ca0364345921097af12140dc80630132033437d87cd0e4e1bdc3ee874103aa08cc18393370d464d7c5eb533781ca03643458e3f1caa09e413f82e097af1a243438bd6a6530c240e487571b31364618481c90eae36446cc5327890a36043ab81b901ce03640318689264e0e6c6cf932924ba368497980cd0bba45fc22d86fb253a36b41d583bb0f9a36ac3be9340a6531d5c0dc80e701ca037c06c80630d1609f49648cb3006607b46818d9d012e00e412780cd23fa1bdc2ce85a50fba36b4186c6e306194c9e2428d81061207240ea81b900c6026406686fd0f7e1e646e793258d4614fa90dc6890d0e38fc909c6a3191d36462428d810372018c04c80cd0df61f343be83090392075407380d90d1235c48bf845b07560eec0318dbf1bae374c2d293409ae31a243458d711b9d360618481c903aa1d5c07286890d1603d407780f71b32373c6f48dc71a0e377496492091b8635c66ec8d6f86920ede2ee8b90861345dc18487570372039406c80630d1635a46b88d8d01320edc9928d811ae609f40fb8d6f049e484c6ca82bf1b2247f407a80ef264e35d26c8c5a11b21484e18487571ad245dc6c680d901ce1a2c0728d811ae609f46b881f71ade093c99283b7013206e403186870c1a167499491fd057a486a8fed1fd0469360618491771b1a4c946b883b70eae35a404c81b901ce03940318687056e36046ca860d0b3a484c11a872b0f3a1bfc066932981ea03dc6ba86151b1136061848d7122ee363499280e50d121a1c6c08d850bba3244351921b9afa48946b64d8181ce0364031868922fe116c6c183ab077616946c0803f083e0f4620187790fba1dd41e8521384ae36428bbc30903ae07346b643b781ca036434581ed03e609f46b943098c8e18ec0a38309076e0db49ad4df983724d9a4fdc68908fe120c99a49db9c7a32cc6fc47e18d121a2c57b43b7a6ba0edc99683090fc126ce2ee8e3e8fc31a244ed46d3a2ee0b8a1dbc0e526ba1d5c9128d9926c6484a1dac27d1b850c263ab80e5266e0e8c184921b1b510e8e0e681d91b9d0c2699b935d01ca0c2412b8e91244a3792184c0e5028e4cdc9b2935d01ce036434486470c761a3c3459213066e26cc18482b1056e0afc9908e3f1d2609f496480330c2a116c4fd4309a2a202640dc80e701ca037c03186890d0e0c2474580f708ee033437b86f90df61f743ef87cd0dc61e1c39382350b3a183474985a51d0e45fc74484470756001c186c41708320202184c9b3061a0c248a8811900c60ed411a872b0f3a1e041db8e8908fa0e8a1dbc0e701b2) (q (ReplayFast.packedGroup 6 0x10029b0c02701d54cfe25c80eaa43b04041554c138d16028c167827d00661a24249845a8e93018c3458e471d72028c5f182cf01ee1d22527c2b31ae11e5e24686430c761a1c0518be3059e1d5e2df860c8e9309f42118e2903ee0af470380cd049e00f4184c6fb0dce0202004c757001203d407780f70612368c6818db12412185499f4309801203dc07780f50612039c07286890d161d240e581cd149e4abc9a7879718263a3475d8d6f1d99304e3cb800901de03dc0738a4f255e1d240e586890d0e1a2c6098b91172648743519362a43b304c0dc87570612472492e87490392072c3cb80e501ce002407a80f7149e4d3c5a887150f9a1c1c6ca81191d923adc03186890d16053421a807716d1304e3a481cb01ca039c184800901ea03dc527934f0f2e0d2474980ef255e3a242ee8d1f1d163a1c0698689086a159c60984c308c63a0c2158e908f2f03940738309001203d407b8a4f269e47247278749039638fc0e68e4b0d4607246b981191c92391405f81b900c61a24343853f086a1e5c60b87cd00ee48729a7cb651cb618547564a4f949e1d2299bcd3124123b0a6b8ce390c2a39223a4c309269a00240778d0701ee377490483092392370c3a48d711bd11d2699b800986121d5c07380e50d121d240048dad22fe2d9499f40098e9200243ab8309239249740dc80e701ca018c9b081c903960734962934f019a1be437e87df0f7e1c4c3c3879926ca2d94344936522fe4dbc5a89371023206741a49373a44e3a225a8cd9516a23a4a9b7ce3f1c964c9472753659b0639145a88e86a6c34d949b781d90e921a24343868b26c24dcc6eb917f26020d245c98b910bf237a29b9d36126ca039407383090e924dbc0ec92c503ae1d5c8e4925d0372018c34480cd0df21f7c38987871bd2375c8bf9371023206741a48dcea6e335f46c28b6126194dbe9b283090e9247249a68dc31bd2373c34486870d160d246eb8b93172245fc9b6c6a326891c0638080cca58b4b1415c82bb1d0e2d9474952c5a39238fc7228b6525894dae3e686cca6d34b7423f8e4ea3c74b148f1534f81ce0394344936926463abc9a79334a6d32d9430a8eaf08ee3ab28f3c68923cd4d963a4830901ce03945b28dd6a6c7177474451e39c7e0aec7494df188b6478c1dd8e828e930ff431d86450e9237c4184934da416372a6f8cdf11b9d477e35183869be30c246f88757239249748ef81b900c64b140669363149e4d329b1d1df1be20c243ab80e701ca037c06c8689267e116c8f183bb1b554d363ab8309239249748ef81b900c637c496280cd0df21f7c39b871326c20d240ce801126994d86184935da392370a9adc16d02994d36134827f00124d1e06980e505d14d0603180cd0df61f343be86f90fbe1cdc20f83ad0806167412281ed265609a299fc30923921d5c99cc39b26534bcc6db530d8bba112a962c2b9268d4a3629c927187fa47a631d864509f5478e37d87cd0efa0eac0198063083e4cfc20151df9be2120c2408ecd039a37a26f8c3fd00120c248e4875701ce036403986330d12190c347868b0c2a37c4240847b08ea3b0c7248db11d8e3ae40ec842508ae116c74583bb0692110c2c98e9b08de2db42c292191c1537c600480e70d0e039430a860d0b3a0c243ab91c924ba06e406c80631be2478c763842323be12828f1cdf10012039c34380e50c2a18342ce87570612472492e81b901b2018c21291df080e49740dc877d0f9a1bec06682b9094239228efc6890f1e1e443e687690efa1c0420180cd07560ecc15c845b1c8d37c66f88e91039637926f8c00901ce1a1c07286150c1a167403184251be23a2c8bbc4071d2f1de4729c7dd0f161292707c16b03c937c6184920b24e1374e9058e78936f1b9c3c74009801226dc72a81cb1b8d26de184800901ce03944db92771cce2d9472d84811cc207346e349b7861247240048e390eae368c1a480e701ca1a2434589b71cb645fc72e8b65076e399a5b2c68726992d861a48013033926de3ab8309239249740048e39057206e403180cd0df61f343be80e701b21a247328425136e100c1d583b3261926de07380e50d0e16742cf89b6949f0ff431d86450e9307240e684fa80131d5c18491c924ba06e407380e501b2018c3448687001218342ce85b50e920acc5b081c9039a293c06686fb0f9a1df45b28d9124fa3afc20483ab08b5364612f84250ec92d963ab83092392497415981b900c6033437c87df0e2636b47228d8316a30d2408c819c949f1a343478625093a0c248e4875701ce036434886890d162d446d68eaf1c8a3acc23e83491d52115c9579209228e12cc14182a71d2e10ac5274b518d1a1a3c312830923921d5c07380d90d221a24345848108f64d847258ecb1d760d242128457241212cc69882a716a12d863a482b30d1a039c34380e500121a3c18486250c1a16d42ce8757239249740dc80d90d221a243458d991b8637946eb834904be10943b2847b1bb2115c90484b3054e341c5a8c283149d1d96031928c8e93002418480e701ca1a1c30685b50b3a1d5c8e4925d0372018c1d187651b8637946eb8de1055e1d223b2c3a300120c2407380e50d0e18342da859d0eae472492e81b900c6072c1868e911d0e3a343a4c42509020e0e36a840680131d5c18491c924ba06e40318817061a45dc5a883092392) (ReplayFast.packedGroup 6 0x1be43ee87df0dde1c4c3c38447000e2d849fbce45259209e469293f584fe02a29f9c1bd0132018c0038b61010239141278cb31c050e0e04c806307fa11d421183831d362f5c9fa8e8d037e4fca9fac3fd07063a6c5eb842308ea026403181bd27e7033437d87cd0efa1d229f8ce192592343a3a4c3fd0802101c1d583b327b64a8c7604383884611d404c80630e923a3471081bf27e23a4c5eb85a507054fc623a809909263a241d993ef26fa168c74853ef8ef64c5e3ef8787088d1e0e68f92c91c7d1d2623a809900c606f43a48bd7019a1bdc3ee878b0846127e23a849e8e93124c0de80e901ba108c23a809900c61a2c9f680cd05720af43a48e1907664b2413c84011a1e09fc3c1931727114fb603186f90df61f7c3e687130efa10049f5c1bd0132004c1d9819d06921d229f4ce9327cf1a1c16a800925d14f962768332a7c31a2434393e08eaf190c31d8687055a1d5a9f1c3ab07664f6c75c53e19d1645246e7517785a645da954c1990d0e1a2c9548dcf27bf0c9c1d0539fa3921a24343939f0ab945de23a86870c1a16748bb53dd8d121a1c8a4922d1d15388e24183fd0d121a1c004855d00c6388c1d583b327b64a8c9e08406a7b71a249ecc0a508b5388e24186890d0e00242ae8063081216947114b7b8846018c5bd53d7819a1bec3e6877d08462dee1d9840096f30ad415f8e1a96ef1a3c053846b0d0e1a2c5bc8b7b0bee2dda9eac48b092a3ab29e9c06f058a03aa9e8c6890d0e371c8a48e5ea79f1a2434393cd2292370c9648d06a79b34b49648e48a777393c9648d389d37190c31d8687277505d605286890922116c1dd83ab0062009c34380090aba115c9cd84b50572026400480631c56397c74d81f304a600fc20f80810dc61f743628723002e47d408a8119060e357c6c4816902ea39d29e5d1491bd14f26052868908b60eec01384570d1e0b149b0938f01d52d961698b64a78f1a243438ead2292375a9dfc4b50c494e6e321863b0d0e4e6a9a4c6890d0e0024238855d08f611d49df52eb89d23aa2759c68705a6183475992eb26913ace16282d9269e2d94252842d1d654a6e2af929b1b114d66031859d26b247f299bc1bd01324cda9e2c4e91d6d4e0603186870c1a18542ce93811d8d4f0e24a84991d6d4f0621193bf8abe3ae29dec0d701d20ba29ddc2c90ead4ee600480630d121a1c9da855d0812167430693b78abe3b229dac48b09323b229d9c6890d0e111496e84751c924ec68a48dc2a75f13a472253a7a392018c1d993a70012018c34486870aba1004211939ea74f122c724842308014e862748e269c47157c7154d4981461be43ef86c90dee1f74371809900c61a2c13e801f005e07b40fb8ded007a096400b807d010204540b5841f1a92476c71153978766018c06686fb0f9a1df49cb539d80c6169412791fca5030b0404c81bd00c6033437d87cd0efa391c70c92811c8a13e49d3528180c64a02901c48b0abe1572527c6fb0f9a1c9c37b87dd0dc6393c0518be31c6a0db45eb800900c61a2c69f82c3049e07bc9a8827d046605ac012802f060e0c2c0b48d948ef306f404c80630932480c8e482d316ca39149d593a11c9a1de43be84250fba1f343c586fb094a293c0665203a73a4e8c90184e927554eb61858d78a7574ea47548e4508e61e5c75653a987fa11ec23a8e470f2e3ae29d1c2b3057a386a901c009273a12640de809900c61a1c06686fb0f9a1df439393a1275239149d182cf24054ea624c81bd013213e49d28e19274f4cdc6b953a58d1a1a3c167921d0c494e8e031868b1c4e391472d80a3059e09f412981ed04694e863448687001212642ae80630e920ecc20484010b3a108c30682cf273f157c724474987fa391c3cb8748a73b1a1c24c86430c764e6e164860d09d216fa99bc11923670c2c9324dd39d9a374c15d84830132018c0f9922b0b4a4e6c8fe4e9fa36602640de8e9ea36703bc07b93369d3f3b3415d868922fe3abc2418063019a1bdc3ee86ef1d3e39848d98ec324124e546984e9f8d1245fc74f8ecd1d5e120c15d8063019a1bdc3ee86fb0f9a1df49ce878b00120b149b084a11d854e767668eaf0906018c71685a5080d4e6e1298e609d3f1a248bf8eaf083e108c74f91471d852e967168ecd0c8618ec3458eaf0b8616945d252c985864b226e9cdd31c5948ae004922aa7330024343868b23854e5e2d28408a72b0a0c9c453939c4e167c718475b8eb6387a9b0c0a50d124d829c8c3bb271f03fc2375361890e04349b0845a9d27452c749538d8d1a1a3c310538b80c638d475b8e671d4a094c01f841f01014e2601c80a88dff033437f879d0f8217fa9bac0f526ea37629c3c6ff0f3a1f0476082bb26461a8c2448ea91d8217fc2cf8ebea70b1a34347861a901f02942498689101d4e0e07a847b1b211b4e12986d2a703095c8fe537d88e6018c1d9937ca6ff018c9bec42308051b4e36991f4a6f703d40778d16a6f303d424085a31b210c2618480cca6ef1a343478624a6eb48b472e480f88b6009c99f47f98012123430a921d0d1639749ba8ebf04be203c3fc80ea901f3974348868f0d16203a90ec68b014609f4012921c901f027c69482a70506203a9bac10b1bb14cfe34480a5267e115a90ec6910d1e1a2c051827904fa03ac0fb921ca6df03fc312536580c6108c20353638026)))) (q (q (ReplayFast.packedGroup 6 0x11c430a93010706484210cc14d036a08644d9d3e11d1908660a681b51d16043404c800900c61a240df82190c2a2f5c74980cd0df21f7c3c383831d0e01c48bf8e89114603ac161922691471a2405189b3114d0e0e7498e210d12190c31d868b07fa16942e188a1114632345c780eb058638fc172826714f508660a681b51d16388404c8063090e12242468e891d0e2f5c74983b30b4a033437d87cd0efa100c2128e90836b053400481b508e208649cd83830e3b13a49e343838d1211c434380090aba120c9db421988e21a2410c93231d9a120c23f93351d7d086623886891d3645fc30a8ec308fa3ae20dac1bd029a026403181b504324e6c5eb80cd0df61f343be83831c464e840da814d043206f404c806300124e6c5eb80cd0df61f343be83831c461a24343855d0a724cdc94d43838d121a1c00493b70ab9086634486430c761a1c345848b092a12649da93d51c56170c2d28b8f191e0dc45ea41b5837a053404c80090d121a1c3458219070606d47168e2b1c6a1a8c0868b93115a22bc075834925c506d60de809900c6053410c838317ae033437e87bf0f321a24343868b036a0ff48bf871d1abe0d245c8936d1725357e03880091abe382e7618e4b021a4f0a6afc1bd26491c760de809900c6033437c87df0f0e1c4c527874923cd06d65eb80090d12190c31d86870d16170c75f81b50b4a22845c78c8f06921a8c7188e4a836b1be43ef87370e2606f404c8a4f069207cc0ce82691bd2045413f8d67036a472c69c438380123a6c16480710c2a4fe47158e49057a07cc9c04219837a053404c80630d121a1c34580dd01d20e0c5eb80cd0dee1f74371871d250a380c2448ec31c563b243518b93069239249e68cb304fa09e401c8e0b003e00bc0f6827f049e4d4410c816b026a04ec6af5285837a026403180cd0dfa1efc3cc86430c760ff42e193fd037a026403180cd0df61f3439380e901ba1a24343868b26c616945c78c8f06920de43518e4b250a08ea9b1c1bd0132018c06686f90fbe1e1c3898ecd1d92293c24393870e932d842234383837a053404c80630926123424b8eb91c563ab41d982bd019a1bec3e6877d0812168c763414d829a4d8c1c18e21029a4fbc9cd934308463a5c3a453ef8132125424c84911d0e3a4c74485a507664fbc9be53f58ef64fce3ef8786870705341c1936388e211d423c84732736479a1c1c14d07064e6c5eb84e926c54f0e05182c301d54d8e9cd8099037a018c06686fb0f9a1df43a48e27266e13b46c14b7b814a115a3a4c06308461d22224c34910890e0e0de814d0132018c24a849909222f5c06686fb0f9a1df41c18e2716f638a21c1c099037a018c06686f90fbe1e1c37b87dd0dde124424a80e901ba1a2c1c1842327863aa422484470bba001c9fb4383813206f403180cd0df21f7c3c387130dee1f743718499092a12441c18ea927e6111a1c1c099037a018c06686fb0f9a1df437c87df0e260e0c1a489dba6c606721c1c099037a018c06686fb0f9a1df452792810b4a32cc3b2937d049e381a0a6c09900c61a241c193f51c26276c7468e211d0e06fc038917f1d124fec5eb80cd0dee1be437d87dd0fbe1f3437187870e0e111c1d58013002a500420c84170b3a13c48fe8d7d00f605329fdc00905924fe47488e3f085a0adca024e138d1211dc2398a7c93b74fd41c180090d121a1c3458e1317ae3afc03889db1c5a38d43518b93115e0d2470c8dbf05864cbe08480ea93b71a248bf8099037a018c06686f90fbe1e1c343868b265e276c9fd834917264ffc0de80990df21f7c38984f116a14fee37e87bf0f321be43ef8787037a02649fd8a4e93b710640388099037a018c06686fd0f7e1e6437d87cd0e4e1be43ef87130d121a1c1d58013002a105c0ce859d069208ec8fe9337149e0de403d824f264a25b44ed81831b194cbe344917f0df21f7c3c387130dee1f7437181bd0132018c343868b265e50241a48b93033a000c03f816b28164ffe98693fea8170024a038de8a81301c437c87df0f0e02640048e31088e4b72997c6f90fbe1c4c37b87dd0dc606f404c800900c6001c009807f010206740b5824f06924cbca03c10903c13afe34486870d163abc75b86a3172622b41a48e451c630b0c9fc4e1380121a24343868b1d360b24306807122fe16749fc8e131d7e38c470c842d069210445b44ebf837a026403182bd019a1be43ef8787280a10b42238ebea80b018c729ce530199500e03180cd0dee1f743718081000a47f2709c1bd0132018c7098e31085a386472982b901994fe634580a304f24cce17380ea9ca7394c37b4e13802a06f404c8063057a03348fe86f904ae093c3ef8e130e262d8499953f587060264031868901ba03a423893f91d1a3a1c0df917f092e3a245eb8e93019a1bdc37c87dd0fbe1bbc3c38447000e4fd4913d2271c7d4fd634592c904f24fd468f540180c6001c9968080a7ff1a8c75d53fba64a111c75d53f98706018c9fc8471013206f45eb80cd27f6380c37e87bf0f324ffc0de8471266e4c942788d8ca7f71be43ef8713037a02645278b6127f54ffe0de847127fb38b49928e34a7f71be43ef878708e2026422391e69c071a24343868b1d5e389c75b86a317260d247228cb31c06093c50d53f9837a11c407480dd01321a2c24984971d52389c15e80cd0dee) (q (ReplayFast.packedGroup 6 0xb3498e4d4da7ce276e0a6809900c639540de89db1cce0b0406686fd0f7e1e646a68e5b1caa399c0de84e9264a39826a6c14d1caa06f404c806313b6399c16080cd0df61f343be86f90fbe1e1c8f18e5f00121a243438d4d239238e438e92031d3d35367338e5f2422122c71149db829a39540de91e31cbe12346a691c905a64d3c71c89db084a39926a6d1e3029a397c2468e55037a026400480632746033437c87df0e261e1c6a69275274a1d2471c4d4d829a39540de91e31cbe02641fe87971c7247b44ed819d083e044408a81191cae35346ba817723b7016c8ed528d86920c2c57b419b84a6066a93ac68924e91d6e129875aa51713c499b8d94a3e3026403180cd0df61f34393825323e208cc183935ea50b00249d2521187fa18ec32185c30d121a1c72a8e1b1cce39848f3c6a30b4a323a8f1c49d16f305349bb49db8132018c0a69353019a1bec3e6877d0df21f7c389826523da276a453c09900c6033437d87cd0e4e1be43ef87130dee1f743a086e31c3238fc1298081000600140ce823306de0b8a38ece551b12399a1c1cbd716f2452a0cdc3491391053600486890d0e0b640a6806f23920b140cd84710706478c9a7871d1d2611fc763810d01d622bc2fc88a68e3b4c8c38e8eaea3c70e0c23882c507fa11ec76393610c2a1b62763d3c91d710e0e238847508f211cc8f38b6527923aa20cdc14d058a00240cd8383037a4aa491693dd244d0e0e0cd814d058a472403782d900121a241c18ec7245a478c9a7914b1b863774086936101d6229c2ee8dd8a3c737742448dd69d8f0e0c0cd814d058a472403782d9001237c49a788a325d63a9475948a39d163a4c0869361114603aa752c6890d160d246c488451d493ace34486871c9e38fc72486a3021a22bc0754df1a7aa293c5b08d711ba636247574dd39d1612247434d898d121a1c34583490d462e4a6b8ca4f1d92122475b4b619c9212247224a4f891a125c75643838336053416291c901320024343868b149e0e849058307064e2d841c1914b1b1204649468dd3273e0aec9324b61949e05340048687058a1a2c1d083270336472404c806316c2452c9468dd3091612447248eb9057635c26c4ca4f029a002434382c50d160e84193819b239202640318d891ae64d8415d8d851ae303349b193f30df12d861fe863b0c8a4cd2527c19b029a0b148e480990012018c34486871be235c48f180cd0df21bec3ef87cd0f0e1df47598a4f16c23a7c2ae93c9250a4f041d993632771293e04c8063029a4724162819b1be235c48f180cd00de002434486870d16293c1a48b93108a1a8c752c0eb021a3b226b8c2d900c61a1c30686151ae2167474593e31d8e0ae4212928a9be3066c0a691c90132018c6f88ea523c603349088e8b09163a32908c6f90fbe1e1c0cd8ea5029a472404c929b1d3e122c24893b526c63ae2752c499091a3b0a6f8c19b029a0b148e480990012018c6f891e3019a1be43ef87871d4a3ace71f8e8b1d264d849b18e889d4b026403180cd0df21f7c3c3871301ae066c0a682c500de1a24343868b149e0d245c99341033a1a8c75280131d92451c22393869be30264249848d1d723a2c72483b3057203341bdd3170df1066e0a682c500de0024344868b24220dec0de92a9021203ac0cd884486f70dec0a680090d0e0b14974437ba4220534162809900c60dec96280cd0dee1f743c58df11d664bac997d3431d19228e4518e88a5d7472400486890d163abc9e293c9275e0d245c885dd25d53abe344868b1d5e392c766917f06920edc75d4eb396ca3acc7574df18132018c908814d058a0dec96280cd0df21f7c3c391c90d1237c49a68e3f22ef3a4c743917f26e537c6908814d058a472403780090d121a2c5b28e871c8a0d246eb8845265d0dee908814d23920264004806308460dec6f891e3019a1be43ef878716c238fc749936327923a225b0c6fb0f9a1df437c87df0f0e1c4c0a691c9013200240318e9f279210045b092849d3f02647668e4b1d3e4d8c75d4df1829a108c031917686f748440a682c5239201bc04c80630d120dec8f180cd0df21f7c3c3934d1c7e3a4c9b18e89014a37c29a6d211029a0b148e4806f0332002434486870d164d3408480eb108a22bc3519314a69b05348e486890d0e1a2c6f486a317260d246e1437ba42212740a682c500de0024344868f06f6373c08480eb1abf027c0528bd588d622021bdc14d058a4844343860d0b3a472403780990012018c344868b1abe042407580a5108a22bc5ea837b0199357e21183fd093a026403180730d121a2c6af8dc3019a0d245ea884516d2115c22d83d5088548460a69211245a4d329b1c3b32619374e6e98e4aa66b126427d5211a4224b8e24e9384a53747247258491250b1bec3e6877d23924e9c7234a4f8dfa1efc3cc9325149d48460a691c90132018c24c8493092e489c9088e871c8a3aa415c80cd0df21f7c935c7130f0e1d22913c1bd037e3a32908c09900c6489c066921124d60ae4735526b829a47249088e3ca44f4844249842327da39aa908c49709320534162806f0c76191430182491ceb0c7427d4d5f9b9e0ae46e14bd58df61f343be86f90fbe1c4c9be937f27d63a220a6c0090d0e1a2c914814c8707185473a4219a4d603320dac2b723e905360048689029a06d4745810d0432) (ReplayFast.packedGroup 6 0x1a244e4417596f21de4369811523c612044d98115090211ec8f1814d069227ec0ba934893f7099434886890d1e1a2c75d9209054e34c44edc28314a51de608a847123c605340048e5f0ef20b4c9a7880f08f639723bcc14d1caa1b4c08a86470c761de472d927508fa398427c8797866e1fe23bcc11523c6053423d84811cba05d473046d3822a1a2434386d326461d5c3bc848308fe1e5c8a489fa8f2f1a2453e47798d121a1c3add3cb1d991d5e08a932323c61a247648ec3090611fc9e3917f1d711bde93b8e668da704540a680090d9638fc36992dd088a11f43bc8e4a8da712049d493b31c951b2e23893a48707397c71c82cf243904560a689db022a1b4c8a5881707061b2c3ad86cf80c601cc34486430c761a1c34589c9143628642fb82670bba4a4c50b46cb829a045436988170706452c4ed91e30132066400480630d12190c31d86870dee1d5c72b8e1904a6286c50c85f7142e170c1fe92dd0d9e491436580cc8eaf002434381150d1603a41ce46f7a7323922369d3e702290b7e16a839c8337018c369411593b6478c0a6809900c61a243ab819b23920c3406686f90fbe1c4c39b878705be1e5c37b91771be20c343ab80990d121a2c1a48b91108a06749c68011022a0464134827f05060a049578a4f26e236242ee8eaf09f23aa237bc79705be478c3ab809900c6276c0a6819b23920c3406686f90fbe1e1c37b87dd0dde2c1c7458e9326c63a2490493951a3d2c1e3cb82df23c61d5c04c806313b605340cd91c9061a033437d87cd0efa1be43ef87370e261a24343868b06922e445c98845033a004c008811504d209fc1418281271a293c2fb8408949f359c69c8e1700b237b23cbc19b239238f40cd91c923c638fc3ab89db029a0c343cb87f9a6be2c1a3cbd1c901320c1c18e92d485bf478c3ab809900c6276c0a6819b23920c3406686f90fbe1cdc389868705a60b7c3cb8e8b091a18345b2859d1d0e3644748479785a601bc0a6809900121a24343868b069221140ce801104d20a0c9bb848d101e183407587f90b3a040469a8b652706349216fc2d323921a1c724848d0c1a2d942ce8e451b2239320cdd1e30eae276c04c80630d12066c5eb80cd0dee1be437d87dd0fbe1f3437187410e261cdc3c387270f2e0b7c5278e8b1d0e3884749917f04a63a24941930d0b3a0ebc8a68e82949f478c1328df117ae1d5c04c86890d160d245c8819d002209a414192af149e4b0471a4a4fa3c61d5c04c8349033a000c088868b0d12210c3438b930012018c12991f5250601f41838e9f02d605a45a842df8f2e478c3ab809900c6066c5eb80cd0df21f7c3c389db0d120b7c7458e871c4238fc8bf82531d12293c8a68e83075e111a527c0a30d1616746a442df8f2e478c3ab809900c6066c5eb80cd0dfa1efc3cc82df1c6a4e8452742df8f2e478c3ab809900c6066c5eb80cd0dee1f743a089db029a1a243438253271a388c16f8e2b14363a7e344868b0bee2e441b882e29c574a2c75b4e238f2e066c8f1814d00121a2434382d71c9e4b747228df1088a01c49408eaf0d4622bc075810b1b850b7e05180cd0dee1f743a0868b043247f418381ed26be09ec13f82de8f2f478c3ab809900c6066c5eb80cd0df61f3439386f90fbe1cdc38986f70fba1b8c4ed814d07fa4e343cb8e230692388474982530b4a4a0a711c63b0c86170c0a680990d121a1c3458b91172621140ce8b8f002204542fb82691ace4e2c13f828300b634e46f6c10101651e5e0cd8bd723c61d5c4ed809900c61a2c3cb8e211c7e3a4c12980a30b4a35268fe88a783da09ec13f92a08f2f05348f1819b271a1d5c04c806317ae033437e87bf0f321bec3e6877d13b61e5c71a8e19114e388c527d3251c59229e07484871a920ecc7144797a3c6066c31d864307fa170c3ab809900c62f5c06686fb0f9a1c9c37b87dd0e82276c34582530f2e028c95082e304fe4d7c13d830703da08ca3cbc3fd0d121a1c3458e4f25b216945c78379191d066e8f1875713b6053404c806303361e5c9a980cd0dee1f743718a4f114e3a1c710825303e64d648a68e8325fa3a42453c09900c6033437c87df0e6e1c4c4ed86890d0e1a2c1a48b93108a0674008826904fe0a0c14088a71a9b018c06686fb0f9a1c9c37b87dd0e82094c9824a4fa3c61d5c04c8063029a1e5c9a980cd0df61f3439386f70fba1d044ed8e2b1d16094c8fa830726be0b8a3cbd1e30eae066c527814d00121e5c9d28e3e8f2f35348f187570336293c4ed814d0132002403186470c760acc06686f70fba1d049428e1904a60b8c9af8dc3066e0cbc085817b25651d5e0de93e1244d066e3ab819b029a4d4c4ed809900c61a2434580cd0df21f7c38987370f2e38841a48845033a0044134827f05060a04453cd0f252e37b23cbc6fb0f9a1c9c37b87dd0e82018c12991f525060c1c2d182e326be3a420cdc9db23c61a243458e2b03363a2a3abc3fd13b6353424687970eae38fc0de88a7084a39326a6c9db23c61a2c7158e491d160af405182cf04fa09e40de81ed04fe47c24edd1e3029a00243448e5f13b6353473388171c3629ec72d92751ccb122472b8e390bba4d5c50c4e57859a487253dc8171c36399c34886890c8618ec347868b07fa16942e18c8d171e285c1278e5704ca17741338e5d14f648241534e579c72))) (q (ReplayFast.packedGroup 6 0x4548e486cf0d121a2c06e8009035e00bc12286430c760ff42dc471d81364992367c079073600246d88db726c24bca0a6c0790e0e1c740ba80e901ba04541cd80090d121a2c5eb814d1ae21de48f981af005e044408f827d16c2177436788a1a2fe4d8475646cf8d9e203c2448ea88ef336c42448dac8e3b03a406e807907360024344868b09164ed42488db11d7206bc2ee802f04fa39220a6c63b07fa1c1c07480790012191438e936102991c7603c8175022a2f5c00491f908e203a406e807907361a2c6db8d9f1b5e4bcc04e8cb3259209f46ce8d0303da03bc9ce4707822a4b8a367c47100f20e6c03186cf0136033437d87cd0e0e1de42ee8e291b0a1c746ad477980c636546b3871d1c691b3e23880e901ba018c03986cf1c3235cc04e830b019a49b4969475b8bba35ca38ec30b25a11b4e72785a51c3106ae03c8db71b3e16941fe863b0c86170c16080f708e2018c34381751b661a8c46680cd0df61f343be9364822b01e400488a10c2a01e40048779022a185438486d303563a6c38e84e91c2506ae03c800916ca4f4c6d682e703551c7634382c9022a18342ce8615101e01e400480630c8e18ec74d807109d24fe40ba87f9066e47cc6cf8db5057a095c68d46d387fa1b4c74d47098d121a3c6af46d380f200249e9810905ce06ac6cc41158c2a01e431d86450932125c3698115029b05346d846d380f212640ba849708e2038c06e8615101e0b2400480630d121a2c3698dad01360ae48f981af019a360c088811f0df635643e6816d0e0e052c3ad830b1c4d045603c8499092e124c31d8645022a36bc0a6d1f309f5045638e91c900f212640ba847101c6037430a880f0592002403186890d1605348f981af005e044408f82450b3a4df408a877f05721efc6b98d4b0e124d6a0a6c71d239201e424c817508e218544078da10572053238ec079093205d4249847101ba185440782c900121a2434589271c521b3c6d782bd01361c72493c079093205d423880dd05920024344868b124e06bc017827d13660ae44fdc2bd1c3126ce1d9809d0846185440780632465249e03c849902ea11c430a880f1b3e0af408a88a38b4636d2450d1f91b51210e5b291f91b59203e03c800901ee1de68fc8db08eb701e400480630d121a2c6d691f3035e360c0178111023e35640b6814b060e2b6238ed1f3035e361408891b28dab48d4371438380f20024344868b1b5238fc05083828da701e400486890d1636b41c18e448d9f01e400486890d1636bc7238383a4f206ba0bac1c1038a36348f98db2829b02742119404822b018c04e86d526f901e60048689022a03d407b8079029a4dec6e38e5f24124dd40ba914b102e29ec70d8e651cb505d616a9224829b48ac03cc11501ee03d40ba86cf00f24f4438e8e6080f31b3c004811501ea03bc07b817507061a2436982c526c205347498e890bba286404c8115017e1b3c0ba814d1d2603dc00486d3058a01bc4518dd301ea03bc1c193611d124d8c3c487cd0efa0ecc031807908010536004811501ea03bc07b817507061b4c16293610d9e03b4344868b06922e4442293d3091605346c49344829b002408a80f501de03dc0ba838301da1b4c3458689108a4f4c6f489c90912122c0a681148da71b3c004811501ea03bc07b817507061a243698d1f1d2638849048e890bba4cb450c46f79c423a4c34486430c76170c74385a519191b4e36782650012045407a80ef01ee05d41c186890d0e1a2c1a48b910da60ff48bf86f71b12177475791491bb11bde344868b0d9e0d240ba8e350dee27223abc7730ee20ea237bc17504ae3b42369c68b0d121b3c1a481750c8618ec2e18b8f139205d4344868b17221a1c5c985f71c6a04546f486470c7601d411789271cfe2bdc0bd83368d9f045407a80f702ea1a2434386d326f64f4472a8e671c72027c7308be30d46386c3678a1a8da7002408a80f501de03dc0ba83830d121a1c9dd93cf0f061b4c03791c9058a370c7258eb30d46122454b896d00ea286a369c11501de4fc407b93cf02ea4eec00480ed0d121a1c36986f71d7e01c470586a3115e03ac1618a1b04ae393237bc6890c8618ec34383fd0b4a170c4508c8f0d46382a369c009022a03d407780f702ea0e0c34486430c761a1c24485c31c06169464786d30d46109476546d38d1212b460843838d12190c31d86870d16397c7458ec9279a0d246c48b9117263b0c2ee85f71d722e3c8bf84911d8e170a0bac11501ee03d407680090d121a2c0ba848d0c2a0e0c9bd8e55013e0d2442180eb05a6386c4e486cf822a03d49ab45f9a47e1dea0bac11501ee03bc07a80ed00121a243458e5f1d1634b49e682c90692027c42180eb0932125c4e4811501ee37740a6c6890d1601d454b8926822b00240a6811508e2032c0ba85f92296205c37b875709064afc72b936904a61b3a2fcd3e702eb045434486870d161b4c0ba93230eae1de41a48b91172617e43ad4779822a05d499191e30d124c047498e8d22fe120c9e341758da60454238800916f205d40378b6505a6203c3bc8e8708f63a223bcc47100121a243458349108a03ac25c8b7282eb04540ba8779264e4cba3bcc17516f21a24323863b0d0e1de48a487f9066e13e46eb477993661a2c34486d306921de47168253139126ce08a8779257a094c36983490d16) (q (ReplayFast.packedGroup 6 0x1c8c16f8071092e185416486890d1e1d2408280eb013e2f523a4c6470c760cdc00486890d16333465f928d19b91c8e16486470c760cdc004868919a238fc70c8d7300d6041418582df092e20dc07542df8c76191418684fa835706ac16f808f070645840d582df1b9e023c6f48dd906921a2434583b688930d24343868b089217745d586a31749112631d86430b863adc2248ecc811f4ca404747078bba1bda367cd891bd11126344868b069236245c78e350b463b421c1c0090d121a2c66e8ce91ade33e216fc1ab00da002434382c9070604243678e9b0c1a03ac00d82df0892330216fc10900da05e416f444980121a24345844919b91b3e1c180090d9e458466046cf89320e0c00487070d9e458467847078012458467446cf8356497436787df0f2a11c429d46cf892e11c43c386cf1d0e0ecc22346cf88e249aa22dc7870e2600243a48cdc870736641c184f11d350e0e30a81ab0932373c1a4868d0ad61a243458b8a835f002466241ab80da045492e80090d121a1c6688e471c32019c0d58e4f08fe370c0bc837b019a06bc0048cd102f204140368e4b076a10e4048437b9c8e393c23f8e1900ce1bec37e87cd0f7e1df43cc837b0706392a1bdce471c9e11fc1bd41afa29206bc72443b59c9e190c31d8e450b861b4c90d439b82e602221c1c4f91c8a0ecc369840881270604049437ba64a38fa0d5c00919a2041403686870592370c0bc81ab1d361834075801b05bf104404541ab9c8e185472484731c32019c0048cd1022a497424b81ab019a06be0798d1300964b820d5ce471c8a0ecc239925d06f5045608a82b9056e388208ac9fb1c7d01e6008819c8013228408a845b1142045403c80090d0e1a2c0d591c31b4106ae0d580791b46367c129868905be45fc6d68445035e032405d80c7022a0e6c03186430c760e0c8a585c3253a273c4c69283247a1b1c90484231b610e0e9f3811485bf228408a80090d0e1a2c8e1811500121a1c34582df0e0d0c3624c8e9a835f00248fc8009022a0c341c188a1035e06ac344917f022a01e403186430c76367c6d68da304a60ac41da914b0b86120c2d28d1b100e4b6a0d7c00923f204540d7845b80120e0e343868b05a20e8418c80791b4d06be0d7830d914203d408a8079240236620d7c1af0d1604540048687055a0e720d7c8a1035604541b680791b4636bc6cf81af08fe4fa20d7c25300f236bc04e81150012018c343868b019a4b6c37d87071b421f3416a8727253e0e820d5d22b022b01e408a88a11b51045608a807900120e0c0d591c9061a1b3c0d7868922fe029403c80090c761a2c322845b0e4636b222dc68922fe0294004863b0d1619143bc845b00f2018c3ad477980f2018c8f9875b9b4649746db80f50906033437d87cd0efa1d6c64493da8eb71a3434792e48d9f01bc24982d3267e4dda0d5c38300f206ac0d7c175092213b436741ab822a4e8c344838322fe0294222807900121a2c0d592751b5a389c07a91f3035e094c08f8778835704541c1868922fe0294004863b0d1619140d58723a3e6116e0d7803108b6124427d41aba7460ed4222807900c636dc6d18d9f253a120c07a825303564f6c1dd8dab083e500c363800d046906ae03c8487092206ac6d843b58d1245fc03c800900c6124c60993db00620eec8e38dab1b4636b46cf8da1007e107c07a825301021b8c3ee872311464a0a1c1c3830eb60e0c5eb8115076a228403c8db70e0e368c6d78dad1b3e027423f8843038205d427c8d689087094c07a80a300f2018c34580cd0df61f3439384f11ad20c2c4538232876b0e0c1da875ba392228438344578eb636521dac11507062f5c45083fd0db201e434486870d1a1a3c6db8daf1b3e0ed40ba92631b310ed604e80791b4603d49cb438380f200241c184571086115c1c18115001247e41da480f930626041b889928ef3360c3bc8d58876b4e8c03c8daf1b5a367c274807900124e946d0839b013a368c12980f500c61a24343868b02ea36cc1da8d4d2542099c5c94457801247e422b4779861605b46bc46cf80f200243448687038205d46b685610ab9115e1c1811500f21a243438da31b5e0acc04e845726ee0b4c306859d1b6a4e0c0ba91491b31115e08a80791b460024344868708ae15742b08d9888af01e46cf809d056605d46d993791b690c369a9830d1c710e0e08a8499070647cc31d864507a3125c27d438380f212640ba848d101e125c23880631b4636bc6d88dad056602749eb414d876648ca08ac0790736002403186890d1604540a68da9261e3a4c05081af25ea00c408f8d5502da0e0c04d82bb0bba3a248bf845b1d0e11c42438491101e3a2c74684230386278a1c1c14d07060b0c71f414d822a0024344868f029a0f448e482c523f21b3c383849d014a115c22d939127a50f460a6807900121a2434583d10ef202948bf845b1b5a00c40d7477987a204540a6800923f201e40048dad0e0e01c471843d1822a053403c800900c61a243bc8445014a116c01883ab0776471c6d58db7253a00fc20f848307a11de6004811517ae47e43bc48a1801247e23bcc3fd0db201e40318db71b3e36bc38385a5076632cc2048d9d0f0207bc127879d0e5608d2383c0792671053603c839b00121a240748707029a47243bc8d7116c217744508ea909123ae23bcc0e901c6) (ReplayFast.packedGroup 6 0x387a369ce1b1c321a44347868b054e11ac687828314a11b3e6df8269822a0b7c1348457861a012c03583a382ea063c970430d8d1e11ac186834907451126348868f054e1a243458d1714a6342c0ba840d809e45620bac6470c7605d21d1c6890d162dca186c6910d1e0a9c34486470c761a1c3458e3914ca2dcc6228d0b06f2013c8ac832f164909a608a82df27460c3407d8067037a02646e1834903e60e8c37c87df0e6e09a413f925a8747377423980cd01f2371a186c68f08d61a243458dc306922dca16fd3a3037a02640048ccd19da334466a806701f211cc1a481f3019a1be43ef873704d209fc1418281196e332404f8055035e03f4059411580121a2c08a80d901ca06e416f8da91b5e33046cf809d00ce0af4186808f1b6e32cc964827904fa11fc6ce8d0304fe007c02181ab01e636c48b18d98861b367c15e80671b5e02740dc80e701ca0364343868b0c2a18346da8db10b3a11cc1d18cb3259209f46ce8d0303da094418643a39b5e18546d8847301ca039c343860d0b3a36d474d809d1b3e002466081b9074603cc2068d02874736840f982bd00ce00246608d1b019a094437d8da71b3a1f3402791830e4e05fc11d830b1ad10c3607991fc85bf0b7c08a86470c760c3419b83a3001233740ed8e6b031e0cea206c04b0c2a034c06f80d90d1e103216fc6470c760b7c3cb43b580121a243438ccd197e33e4678830b0e450b7e1da82df07fa045407280d90d1607240eb8449035e10dc367801f04fa115a367c0d301be023222bcdc30d9e3aba224c3b5270910363c380b4876b191c31d8797022a0b7c0e480e70d0e039430680d301be06bc0af841101210b7e04c811501ce4a1c74d86d905be3a247108e931d0e45441d985a5061a35f408c83b50bba38fc3c18cb31bfa010c20643b581ce3a6c37b430d8392373a16fc63b022a039c74d86430b86191c343868b05be38a476092a3076a039c74d8ec1254618ec32185c30d121a1c0eb92131d750b7e08a80e71d3618ec32185c30c8e0b7c19b830d039a112422b8dbf061635b222bc8a327264adc45144498c76190c2e186891c6a365475b830b1da2168c59f43b5866e36141858afd169e0dc4586430da3d20b7e08a80e71d36039406c86470c761a2c0eb82df089205cc13e86d302eb0cbc3fc4173876a392a08ac0090d0e1a3c345811501464b24161827d003e00940ba81731b5233046cf8db7020a03ac18684e90e0e1c246d9846b1b6a1a8c2d08c52861b05cc0ba8db71b3e36a432386430c76170c6d685a5061a0cdc6b4830b11450c360b9800919821a2c08a80a3058609f43698da682e705d4345811501460b0c13e80250d1a1a3c0b987070c3505ce08a8265061a1e0c6598dfd00863884033817526023a4c74480990d16028c161827d03da3a1c1d985a502e635f408c840d802e1b243ef877b24f905ce31d800919ba045434580a3058609f401780252592191c0b9430d813205d4345811501460b0c13e802504f209fc9648cb3037a115c383840d06191c26082840f01190c36004830d19d11c1e086848901d5103608a80a30d160b0c13e802508ae007c08280eb081a0232186c00919f211fc666806706191b4e08286d288af06f404c817517ae1a2c08a80a3058609f401292c90c8e18ec36c8707066e210c3f084571c52361475c8d2901e64cda22bc68f259211ac0518cb305861a2c13c827f04fa009404c81bd100e18ec32185c3250e07b413287091142229c70f84571b7d229e347846b0d0e0c2c6808d8316ee16941bc8c5291431a1c45088a38d122cfa450cb290bee2cb2384c0991b2a3b249dd8d3f1d6e04643844843813206f431d86450e0e13ea403c6d9250e0c343f082de8e0f18ec0ba86d9250e1a2c08a80a3058609f4017802504f209fc9648cb30c8e1c1c3f0830d02e70414369832f02d205cc0bc92c68fc304343cac48b01d51c1e0ba868b022a028c161827d05be041438342df8c76190c2e180090d121a1c6668cf919ca479c67841758d16045405182c304fa002431d864505be035c24c849702ea1e546604175822a0b7c24b849901ae1a2c05182c304fa002431d864502ea33743cac70709f50b7e34580a3058609f401293f882eb02640ba8615022a028c161868b04f209fc13e92c9196609949438e9b2756035c186870705bd1c261d9804301e602a400b936b0de51c1e01780250c8e18ec369832f030205a2369c025003e4ac2186c009199a33b46648cb7057a010c07981aba52202a208ac11502ea023c0de81bb244e3a2471f8e931afa13e43834175861a36a40e08175035635a2186c1bd0376489c6be81ab89f20c3208ac00903561c2404786d3022a337473584571b9d1de6026804b258d115e082818f03c10456323863b066e0454343868b0692115c7148d851d82019c0f9811906162c0c57f85f726ce08ea22bc6470c760cdc1a487950d161de41a4868b0616115c98f479586921f823bcce350eb7177498f46d38e12023c323863b03560cdc08a86890d0e38fc7238e191ae6393c185847f0da61d6c99b93b100123344082806b0d1e39240798d1300961de43c3c467086602323bcc04b013e041405a475b8d121a1c72587238d462d02369c6890c8618ec72285c30da62cfa384c1ab00120b2430a8723198201ac08282df092e1c2407547238356))))) (q (q (q (ReplayFast.packedGroup 6 0xe0e081818f0122079428e834486f701bc0e4831d02d105d61bd834902ea01e408a91c900121a44344868f0d1633541d189c916b20b6c5298cd9054607d41c143a380121a24343868d0d1e33e493183a28707053c169806f0c761914121831d25dd0dee03c8115239201bc71e800919a2040c0c78449011105d603c8115239201bc34886470c761a3c084837b07060edc22d853b0552012c9788089031e0cc473f81751ce114ee08482c505d10ede1a480090d121a2c67483b719f1116e206853a86f701e4084811500de00241bd8ce90c66012c22d808886f7045403c810900de0e0c1bd8633009602240c880788c67042416291c90d221a3c319840d05520ba2319c109058a01bc323863b0c66007c00d8ad9048a0cc457786cb839203aa319c10900de0644044453d80660fe229dc06f0c8e18ec027876b25e20cc21bdc349029e18541bd800919ca14ec1d9814f0012339430a8ced19ea108403483490572042416291c924ba18cc34486430d1e1a2c174930904fe33242ca81f115421ce43e6877d080627242e48b8c8a771854344868f0d1611ac5b94383822a01e48e4800919a20e0c224c04d0096352c0d88d12870700248e48cd1021201bc044818f1c790b760fa8226819b05640974079822a06bc03780790ef2041c0664079a6ee01e416e8115058a01bc321863b035e04149c284e90b72091400f80cd8882023203ccdcf1bb20454162868705ba1264306859d029e18548e4925d035e04141bd82e904fe4d7415c8349070601e46ee8dd71bca03cc1d984211a0e100c984877b1b761f7c0f88737154101e61a482b904fe0dec0de80cd0df21f7c389873700f10e0e0a784990d16019403487ed1b06075c9e9437b88f611cc75642dd9b9e045416e93851bc247241c1849d058a01bc31d86450ff20c740ed837b1d4a122427d43839cf238f46c48e7e86f70b148e4806f24e237c475942dd822a053c16e8dca80f301e455042dd8c76191473a87f8829f125c5b2411586f6053c08a8da91b3e369c6d1800919821a44343868f0d16103416e8d9d1b420a8c1268281101d0dee0a78d9885bf028c8a2414f822a053c16f8e211cd639540048cdd081a37f412682dd1caa37f434886890d1e38fc151828113110b7e0a78dce85af0b3c306417380d6013c046414f829e0454346868f0d121a1c16f926302e505d634583490eb505ce16f814f022a00240b98ce91d823aec351817505ba39c20bac00919d20dec2068e7082e70b7c0a7811500120e0c16b817302ea33c473c82dd820601ac051868b031e103416e808882eb11fc9d181bd0c8e18ec35181750ff20cdc0e4817b22c20264224845781fa0782224c6890d0e22ac96783b5819a1bf43df87990a7905ce08a814f05be0b5c1c183a302e6392c22b8709089105ce08a814f05be0e0c323863b1b1205d43fc8e1902e6072419b43a3801233446c48cf085af0e8c16b817487074e8c0de800919f2399c71a8ecd00ce4c8c0ba87f9081a0c1c70b81ef049a08cc395879d0f3614ea1bdce071cba1a44343868f0d16391c151834914ad0b5e05180090d163354081818f081a0b5c16ec01f009625a413d42d78012491c66a4173822a053c16f83a30d9611fc323863b05ba05cc19b86fb076905ce16f847f05ba03f404f814f022a0b5c03680eb02e60e0c384845682e7002466881730912115a16ec067022a0b7c1d1814f274606f404c82dd0892344c078837b01991b2e00486910d121a3c3458cf91c9e4c5420682a31c2e0a0452943a38012335471c872308ad0b7e16f811507461b4c0d743a3861a038406a81af02ea4b1c0269216861b028c348868f0d1648e413c4269891618820a7c3a30d1e1a4408a826901460b3c345827904fa07dc15586cf01fa07b400f93a30d0e1a3407381c90c1a16740a7830d0392002466692cd197e019c11a8119061637e21d1c68f0d22045413480a3059e1a2c13c827d03ee0aac36780fd004a007c9d181bd01321b2c075848d092e4a1c37b83a30d160b3c051827d03ee09e413f8009199a493c96692a08def00241d18cd48d9f04543678268829f16740f68025003e4e8c0de80090c8618ec346868f19aa386c6ba932100ce046411d86250b7e1cac21b879d01161c2c0b5814e8d9f1a3c34880a3059e1a2c13c827d03ee0aac012801f0d9e06ba186d1630c490b7608a82dd08921d24391830c85bb1a4434782a70c8e18ec19b80090d12334471c8e191ae60c2c0ba8a4b081a342a134c115001209a46748e470692376416e804b22b239c222dc18f1ce10b767238e5d0d221a24347868b054e276c6944269822a09a416f86f70e46112438483490d121a1c8a48115274606f404c80090d163334678806708fa116c3ef86f90e4a03343fc8b59060e0b748fa44498692045434886890d1e1a2c153872713b61122393c0090d121a2c4ed8cb68e470d2434480090d221a3c3458cd502ea10341518df514a60a1468b87098096458a37bc6890d0e45249d181bd0012334471c8e191c96019c23e81750dee1bee02591588def1a2434391491c96026468980f1019a1bf43df87990a751b6637e80cc85bf04540d782df0da7012c03586cf8c8e18ec0ba87f9066e05fc97042df8d221a3c1538dc30692371c344868b14a60a0c6834269822a0b7c1348e1906921b3c369804b22b2) (q (ReplayFast.packedGroup 6 0x7cc04d806715412f5e0bf83a297ab0b2417446cb80da1b2a5d5c6190c2e1a7a5d2c56303cd2e461cf82f522e92d6616381d90fc11c860ec8b5884d707c4135872104352de61d6840096ef01741f9463383aa01b43194b65877e0fda5b0c2b10b4217ea5acc2d522b52d4621f91dc967f00cc1134b2d860246d43b683a488af1224261429f8396115a14ec29f053a1a7a594c3b907e52c1e01983f496071e8438086e325be020457fc00708012bde34e86970c492bbe15885a122f208d256cc6af073d2a8698892070e762a82528ca51072d2aae0128220954308cc136830713192a5e8b4822894fb020453dd20d03692996328833e94af013c9234a5382d60782528c2d50d61293e1d68402949709fc0594465816a11940f34a198cde1ac24fdc1bb02324b0a4f1c4bb0c49276e16a82a5892e03aa150c2a50d3a0a824e7c4b30c4910de21b817293671abc16a839e934f00bc114498d868e0e5a493c10108c602da466c3b907ed22ae08581e28e870abc0f8874304d50efe1df83bd0c9d115e0c28456914f1af433785470d611c8639087389147042c26148a18e5245b40aa484d820202ca421c677066d203e33b832e866b49bc0aa432d865a190419a4807823205523fcc485267906ae04b81aa8fcb019c8fe421980ce08623efc09d27051f76158937883370ac40cd46c780d21b1a3eac09b15411f3604e930c8f9702749b147c7890a4c923e2c2bd266d1f0e23e927c8f8301648bd47bf8d16461a383c0710e0d1eee23a937e8f6f025c9c4408180c6020203ec06300f9020e031808280ff018c03f408580c60212119c067046502a604b80a884d7026c135419d81320672202c0690809100e0348402880301a4200440980d21022203c069080d08de03382368477019c11d423580ce08d211cc06704710556032815482a301940a8415380ca054a0a5c0650295111e04e844684db026c136444b813a112a1bdc17b06f51ec63ea87ca8f4f1f543d346cd8f9a1b32390c7cd0e411e863ee8d808d8b1f7436247858fba1eea3b9c7dd0f091dc63b987708ec31dcc3b047538ee61d4a39fc7730e7d1cce3b987328e371e8438d47af8f8a1eda3d6c7c50f591ea63e287a88c5f1f9431747698fca1ec2263c769098d1e7e3b487c28f3b1da43cf47918ed21e423ccc79d0f811e4e3ce87ae8eef1efc3cc46c98fbe1b2238fc7df0eed1b5e3ef871e8c5f1f1c31744c78f26131a00bc6d7002d1b4636880168d9b1b3400b46c98d92005a362c6c5002d0e061a481bd05720e020dac06703691fb608c806524991e6e07d804b248d1e5e0378ad88eb31a1c3ac47878146465a3c1c0a323251df605191948ef319448c7476b80b24602149c0a30525114e0528452816f027c05b45958ca6165225ec06f0979090e037824288ab029422a4459814a1162125c06f0495091e0378246848b01bc122424980de092213ec0a304f909d6051827484ef028c13b4279814609e213dc0a304f51ade34386b68d671a1c35943618d160d82358c6870d611ad634386b48a631a2429845338d1214ca29ac6890a6914be344852e882f01c420b416980da05a2045c06b011502460358090816b027c05a40b3813e02ca2c9c6530b25166e329859a8b2f194c2cb45998ca61662270c65509c10236035808c8d0b194434243678d160d9a1b1c68b06c50d7e345835e8ecf028489c41a9814206a20d3c0a1034d06b605081ac8a6f1a2429b4089888a02220bac0a302e91d8e00492a48eb7013c8a7474980a2455a39bc06f22591cae0048cf08e4f0024674472380123382389c00919a91c460048cd08e13002466646fd8012332237dc009197d1be60048cba8def002465b46e180123302369c00919e91b3e35e869e8c670b54976417180da07240bd8168823b07240368171023915a607a927a88cb11942b4453b8392078222dc06d039205e40b444498be60a8a205c1bd00ce0c2c55543d58ace07921cdd26f0ec50e0e2ae84d10a6906be3ce8766811301e44d380790d0e1a2c1cc80790c8e18ec0d791e506660e0c082839b014605d400f816101110e6e1c180790c76191c0d7833307aa48b4082839a87ab041403c863b0c8e0ccc8f2925b00f207541638105013e03ac02586470c86191414c92e1011a081c0ac8035016a102c1ea83ca873747941cd92c68747013c8c1439b809a0e6a1c1c14f035f01e491682c70d0e1a2c1ce80d901be034c1c1868b00f20b1c343839d01a6037c06c91fb0c8e190c3478645035e0e8c02591ff261202340c48207025e00d405a83d50966119a1d1c68b00f20b1c343839d01a60ba491683a2835f01e491681ae87074b240ba801f035e0e0c04443b78fba1c421d1c6910d1e0aa40279183070706249634079870639ac03c83830c8e18ec8f983a2870701e497d8079035e0654426806b0112034c8fc418f8142074c3f041758d161b820a7c00919b1045630a846a811f084c8a14079822a472403c8daf011e053c6d6806908f605d46cc8da31b52369c0048cc1020647246d082b924ba01bc0c7840d0112367400e803700960a041bd8d031ad203c40e081aa82eb01e408a8009198201bc0828d990c66012c044818f1b4d01e60ba8e6b02ea045403c800919ba040c037818f011201340258beb1aa905d603c811500de05d41c191610c8e18ec1d1c3310ff1) (ReplayFast.packedGroup 6 0x207c76f48a1914208ea92ec0230032050292dc16d204d493606f80d103d1491621282570ffd48e628787f4a45b038406f806f00da0cb4335833305ea0e72915c7710fd53cce1268f32a44f01c403786010b8148962129042a43f095478c521d9e020954782506184ae097c830521b851e0ba290bc81f0fe53ab6037806b1d59484e037806d071a0bd419b521180f63c1a3bcc6650ef1483e129824f213d483600a8408a41301c403792038aee16fa74fc69b1d3d4806923801f048547fe15887e48d8f1b1c11a51fd84fa09dc17a91fb86d20d828fcc2bf046947d602580fb01152d460288b50a3e7125c20b51f1a0e2094c8334cbf8d7632fa8f6c2d127bd47a623083bb08a5479e33886b2a3cb46fc12151df838a0b048ef48078376201a8f1c06503864c428e3c0fd016546b626983c90c9d465e15b823a8c470b1414881fd04ed187e30f86950c4546560e08154a327113c687518f81f602328c3c3ef00b216628c0cd8d0d0145ee24983c908a945e669c846aa2ef11142ef51639592256e09a895a903f04d440f51618fa21e942c3515b8c0219b435851598cb619ea8abc4c922a319dc327514f809a47728a5c5710b0d45260b086770a1a4516268852f1bd213ea8a0c1cb1c6944e62bb85929ba716542c9805d1ba544b63d187690bbd44a61eb83e70069446e1ba83a6a0ab3c8c85f841f21813ec685a90c30bba432a7cac22f21913b462bb8ecd882216fa664ccc901013b2e33486848eb319b43ac4eb78bd63ada764c3031d8f1d4c3ed867e9d87027c00d80a30056089c1544ec18b123afe3d4874e9d770bb409a83029d730bb418146ff88fe1bfa75bc0a5013e12d42354eb38ae21622757c0a50142150c2994ea9814a02847544ead9f623b7c12b8fba9d53132c29a4ea5803600ac11048a9807201f208ec11d005203640b4850f107a22a274fcd1f055134c627686b490bb11ec69848538aee193a41bc2a902ef006c0158226823b20f408e8837028e05dc42e46df8dbe1f6a41ec0a5014220be2688534862300e403f8b9f0f6d05de32e82f306de0c4208ec11d005203640c18168823b00a406c816902ee20f441780d901b60e5c067809f014204740f38c8910a60dd482a8f9503623f2a0bbce9f013e3e2c0d881771f653a7e050904a9d270b2c0fe82449d2310ac12e858513dd3a36907814a9d170b1473f4e89840608143274e878c9e08148ba4e8381360abc9884e7f83ea091273cc47b076610249fa844a8d8b019c0f786c49ceb11fc1d985a5081139c62d284069cd736649ec4e6784be4322732c2bd038a4a3a730c0f11da9397e0e8835d034d397608481cb01d5396e08481cd01d509d6161828f03ee09d252bc10314ad395e027808a8fc71f8c3e74e55a28219ea1e2c4d309ee0f14327458b8ae2162a727ce3501d602848ba4e4d8686072c28381e89c97125c3584e49821603f47b64d299a52101a723c4e9078a1ac42d584169c8b0c1c0c9833a9c7f17743a14e3d80b205024dbc9b7094138e62ee85fc9c6b028c16680ea9c630b441214e2d822604647ab4e2b80ca487a714c28303e61d2a713c05d0069388e35e86b09c43040c0c8808a9c3f15f433a864e9c3702bc1534e198906167c2014de9891e37a270bc1d106ba0b341cb4e1386ba1df2705c26506bd381e27e850507e502de07f80b69c07466c3b74dfd816a0a9a6fcc56f0b1137d63358df18d7e1a120a2c11f034d04fe0a2801d027d37b6166839e9bd30f0420b4de58f4e1ed26f0c5e90c490fee2f4869e87e30fc401083fa9bbb1afc34f4dd9820202da6ebc05708c2374e1dd83f29b9f132c2704dcb87d213826e3c1611b8719dc27d4dbf8cee0cc21dec6490b2a164c02e83bd07e51cf63b4873c9b770fa42cc4db58cee05841984db38af600d26d8c69d0d2e186a6d5c6590cfd36a63e8867e9b47368c1814da78af615e401a4da38c5219fa6cec4cb0a5d366626885309b2b0b949994d9186d21a7a45bc60901d5224e44984fd116d363648883a69b134c4c8994d8586a61a7a6c1c66f0d6936061b683a69afb154435a434f85de0d3a6bac1f704ed35ce04e809b1acd35c698987b49adb1d7c6b4d3130cfd359e2b885e49abf0b341ae92fe9ab719bc35b4d5980ce1e049449207251e003411a4d55813a11fc3d04d4d813e03f40754d4b803a08826a4c69d08cd34fe02b80b4870f0d241c34d3996f64f641dd846e9a6b01641134ba582162e92698c3b3084a34b62018d298daa02023cac1cd02161e52692c0650f8645bc0aa46ef8e061bba68fc653044d346e01f80f504be10ac0404d17807e107c20186d500fd344e02580b488b7049422d4d0f8a9e342e268852e9a0f073c09281a69a0714a43b34d018cde1aca67cc4e70a5d33d63279169006a15e41144cf183820c2c0a54ced89a215042974ce9838e069a672c0f3008a02a23a1c2810e85338622080908c1f183c34f4cdd99ba11dc240911a99bb44a423a911c99b316ac2d8864e99ab16043274a538212294a668c0e503c10f0e1e283c30c9d333696f84009993483411a440b8616102c90a8232998b0efc1f94cc18912105a65fc6070d6132ee9068232996f01b40ea80ea99670b1c1744c8d8ac607a2644c66f0d7a151c35a4c5383ae05a2622d1ad07492fae0bf92cb003a491a5f1c1d5058e0c6c1cb4aa1856e))) (q (ReplayFast.packedGroup 6 0x1c47e1908e9c5301c47c680ef00da3fbc037906502624a6c01d80e101be0344011929d034e0d1c7e3908303820af49d6824f20ba0ba413f828f1c5241a27e3c02301be069c1a380e101a201c472f9069265638a6037807120ca07cc15b80ef0e961ce4373807d04ae423a525c13d00e201b47f7811300de41940988f492536037c011856905621b8c39a870319e2420c5258f8d253a397c0d39069068e38a2525c13d1e9201c4098929b00de41942b486eb0e8e0ac412980f501a200645254fc3885a10ac8468463210d3eb60388019004a347c7004aab80322aaa2b2c5650d3d3d2603580711e763b947864eef813607cc3644ee78d420e7a772c193116b037c06881e09163037c0118353034d200e32484e08feb1174270413d80e201ac09e87f5100622c4773806b1dde3b9445a8f0a9ddf01ac0118019083a4d547774ee389921382458c7f5027a01c40358f391e75200e3fa806b100622c477148038fea01c403588031dcf4b1c7734eeb80e201bc33985be9dc30ac47704ee988423d22401c13d0fea200a770c2b71e55200e401806b083a22c4772480380d6200c77748b5831a49323fac8b508561fd409e8071254a01c49638fda919719cc27d48c1850e02a245ac071027a1fd487c92c71fa5207e3eb86808feb04f403892a5027a107c21287f5031a3f523fac13d083e10949458fd4827b106407180d1004e006440f813d07e6137c3fa8423084a111c7ef47f580d61064013801907e6137c07180d1245a3bac223ce07098504f645a8023003204f440f88c1088e1fd421284b51fbd1fd603584b51dd5111e46087f5103e111c2128447090201bc03680611fbe3f0c7d6845d08c6070c7ee8f71013a232c73a8fe30c2a3f24954816b249a3eea465c0ef013a01bc7e180e100c200943bd92890de24a3c3db82b704fe09dc7e3444780d6120403780611dd63b8422e8ee90766111c77748c1903e01ac21184211ddd207e03888cb1182207c45a4eed84ce44ba465c8b51196207c03885671f69232e45a881f1196493477648cb80e2064c7da48b580e23f3c9678fcd08323f3c3fa88b500d6009c00c83f308ba3cf47a083b300d601bc791848100c2111e2d184470f8522d63fa84811f9a106401380191f9e0fcc231845d00de01b40308425255e440c81490c91f3202740e180ef1196439c954816b1169232e03790c900da40a4013801907e6117488180610c2a442c92e82bf1cea05ac4654fcf80d601c426f92b11dc53f36038806b2546137c7718fcd08463f3a951c06b25a24a8c79f842522094a8e968806b08464a8c77152d180e24b3e9518fcca583193432084faa57f19ec8db8302a55303d412982b10f4238ac371800300f94a560f987e4a5230adc94a5213860e0e7a7f0c7e30cf93f66068801901693f5e12691fe8e4f009c00c86550ca60fda044c0890e4d3f463389212900706347e847f58fea22c44014fd189fa4972763cec7260d22ee83d842320ed22d626f925c903f137c40f48b189fa4a8a40fc18d24b904f626f818d02791fd64018419103e1fd4458841f258222d4292924d255122d6281888a916322c445a881f1176172c401806b258e3d02458c7f510063f4440f806b11624b1c79ccf41083a3ce2458c8bb083201ac94888b11e813f4620c8071004e006496092a509be4a4c1fb47f590064a8c7e885030fe93f46401807100d64b3a460cfd700e201ac7e88ee69007200c038806b1dce23047eb8fd1885a3f6a776c0711f69230640180711fb23f6c2af881f117622c62e588b09007230421184251fbe3f447f0855f257d1fd63fa807b100523064608507103d2306035806f1dc23bb4460850911763bbc2d188b18ba222d494988b0918301ac460855f25a1230603588c125a348b477548cb8efe4a248b6928f00164b0a460c41901c60344261806b0a4a4a5c26484e108ba3ba4035806f1dc201c47738eef0b82168c46088caa59f4b1c79d4f49883a3d22966c5770b2923062e585d111813cce7998f26a59306341a252c7831a4a2a962c2bd27594b069638419103e4a440c692c5083e4b02962c07125894b1e20c842b084a207c0389291031a493484352c5a49a423a960d24d21114afe95b8fbaa57b46d418245c1876611ec2ce8447081116f62e0863d0b794ade0c9924ca5633f34957c4251fa14aa626f9074a54b4a94215841f21fd4a9687c842521f54a8e01180190285292e52582e0a53f435c14190e4a53b41340d88f8c87f7194c1fd529b80e201b47f7816d1f694a5e2648dcaa52719cc9045291831a137c29252278cda489a946c19303d1111e9fa8446a3730dc48dc528b8046006409d52878766111a910c1bb24414a163e89283a36a0c02940c213260549f676a81b11df549b606f80d102d649b293dd1ab260d49e6038806b1e7610847a0522d80e201ac77784211dcd3be63bc922c9a5b00540028d2c9deb01c4036806b1df2108477a52778846423a93ac07100d63c4c2108f0ca4e317a42c9526d83c648e2935c5f10d3d08c69a886e304621e82596c2ed1659345e1d68d16a4c73afc1805245a6960b8291cc06d1dbe01ac7834edf9f6605b47f5481fa47205ac285924d0a0201c4037806d103e3b7c0b68fef1fe649147f24edfa472142c280816b249a497440f80711f6a3eec212886a903f05ac92e924d00d6) (q (ReplayFast.packedGroup 6 0x4bd601a82fd25e7135432752f18cca32fa977c64909f54bae65f86bb25494ba626a81651b854b963248165025d4b8e0b292e189aa04ba96ec05d044d4b6e2fa861aa5b3380c1d452d58d160e4495752a386d21a2c36192b10d3e4504951408f8ba6023a969c3a9122219ea968c2c1035537763288ddca59f008411352c7896a34e2958c6c30ad54abe35d86b5254b18c434f52a38c7247ea94ec0590555469e1a791a726051f8e3f1867ea53715d42fb85e6a51b0dc45d0528b83ee166293ec0e1006949e63a98302a4eb3634899525d87da496e10f8598a49b12cc1f08442a47335846a986a31ac9463e06880af231d1ec63d887b4a45b071c0754d6d8cb235b240ec061103948966b89158a40319648a151f98ba6417a435c06110d547c6167861ca3db07f4165827ca32f199435a518f806a12e4237805d05ce0aaa8b0c26f034603aa8adc2cf0c3d455e0e381e69c8f13bc72341eb8b8a07aa74fc6991d3d418683091f09f2b17347ca4fd581f20b8a732c0671cc934960e18d24870f0ae41c3440b857a102a577c25515dd066e07a819a9e13192c7ea48c1893a3c22021c0431181417616292009dd310947744fd3837e0672777c65522ad39c62418e709cbb0b1c72e49e38d86278a4e7c5eb139d1f5615c87d48f9b11fc3e647cb88f61f2a3e3c1c50f8d1f0e03487c29b6f07fc7e94daf83a63bba6d6c1d523d936861ba91ae9b3f07644d94ba5839a2e923dbc0ef0f6d304e04c8689013a36bc8bf8dad013636848e48d9f182636dc321863b20b943e6344868b035a00c48fb80e727b2074403c4293859a0a4a835c6bb22b5012e025918e9fbf074c681470f8d721c3a459c0b500ae41aa40ad0f9012e026c40a88b31fbe22e288acb7b08aa132c889c3bb09c143e640a8215116542162d286c6a10714c43269174a0e3026404d834ea0d700840298dcf08b1419624c82cf01d541762d285c31125413e989867a9fdf13a42dc4fe383ea090a7efc28b0e7a35ca7eec2f5065d3f6e2e482111bf13f6616282489faf00bc00e82269fab0d841b383690f0d3f4e18a82469f9f07d41234d2d9ae219fa11bcd2d046d3f3632585be9f9303d43634fc78c9a0cca363cd2d0d8d3e3e24c81d90d5e15727c4c1f3232d3cf62a88d989e731af435a4f2d80b2050a787d1032216177486c4f0988463f0a782c6750aee16e2781d175051e1efa689d21502a503ee07d8d129dfb132c2984efb83a6051277bc64f077e3bd62bf80348f0707f43c14ef39d1209f2778c049084e16141e94eef892214ac2ae4ee7824a4b2a76ec5ed05d13b56010813a9cc319cc2dc4aab83aa0e7a525c2c5048922c602b80b283d7196c2b791610cf504f62d291f880c301b4035806103d6292c06f80d1027a22c49468ef09163109403688b11f8e3fca458c42300da037c068928d1fe104f60308a4b027a22c4212856700da3fca458c13d0ace01b403580611de104f6030813d00da01ac77a8ef6827b292c030806d08464892030c06103d60d140308501242e04f2362c6a5227a19fa063c1ef1fad0186525813d03d6031c5558edd1dce1064013801900c2140c1fb4061832601ac7888ed50832064c0b5807100de01ac45883e900c218542de86c51e26168c44846c580de01ac780406180de01ac7808041014e044c0358f051e1e3984158847b07661b140dd81c11df63c24030877b0812168c789406180d601840118eef1cbe3c0a362c0610082029c04b811300d6008c93486c506163bbc7848f031cbe49f276ac19300d63bcc7e48ed49de7064c0358f109dbb10645558edd018e07ac0c9806b1e22031c0f58ee7832649d276ec45d11610d4631b863109f50a4e1a8829299e308842cc4aab949607ac0638193155601ac7894aab80d6107478546c58e0a4b0a2b4c3071c2d0ffe77385fe818f07ac0c98a4b083e10941ff80c71f924222063ca4b084a07ac0c9806f20ce0ffc5258425083e04f401d81eb0326044c2b49089084a00240c9816b08321c9c7c780c720be2aac5d5456983d6064c525813d0ad203bc07a8f888ad3064c0b585690d8922c607180d1004e0064261851507e51b1621290708ad310942b4825305621bac3a382e11f1e09fc08985690dc61c0c6788425004a0a0c0d8904f210a384c83543ff949607ac0c98423084a424a063c1ef049e025c07793510dc61c0c92486c525860ffc0638234888f1aec34f41eb827a04c40f5923902d601ac525806d088e3bcc21188b124b5111e03581eb027a05b40b58131247222c42238f3e9163159c926444783d604f40b6927883d701ac0f5844724f23cfa2e0c51503c1111e525806b088e07ac79c4447827a01ac03681eb1de6044c0378f2319ae053c5258fc91dba0104223845d1e7a0ecc796870519e23f3479b81bb1dfa22c45d58f410b823cbc2d1825510093cb604b806f00d63c8c0708061004a1bc43648eef03de3cb478d827704fe0a3c05480f11e5d3f360f5806b027a01b47a48ef2888f106407180d1004e006422341eb949610942119105149610940f5907e9e93044c9614ee583864b0a525cf4900e23b9452590ff085a43f40f5c56703d53f26068801908c602d2772cee514953f1e06f80d103264aca7e1cfc3085210ac8904fc3a22610b488a4aab852e2aaa714c42b1d29292e7a4813d00e2292c8378e291fb2) (ReplayFast.packedGroup 6 0x1cf45528a59179229d45e5473d8d1637743d1873d12b6085453a8caf060a46d43b693ce94eb0854896495b92b64edc504473d94da1cf453847a3947a2b34564913122591da636184b5088a29d45528a59179208545e586c3096a11142b8828d0f461da496d85de94eb29d49e493d5279631da9ead3d5279631bc10a8571051a1e8c3d58769266b1dc42ef85f5266a18829e5c6590cfe1f6c3b893caa7ab1cf453653c9959a2b2439ec5710e7944c6108899c94eb2b4463c8a7518e231ec10a828d0f561ea43a987d722614ebe59187b10d1611149e48ddd178e4ebc56353cd8f523f6c50653af8d7e31946308a6b042a15c489684b318024ebc9e68588a7a304d44ac53af8d7e1e8c3d587690ee24ebc2ef512d8ae20a348968db0a79f2bc450653cd8baa281a9e5c3a905b218929e4c4450f622c8c6348bc7158e31946308c6714d608542b886590cfe450c3e887db0ba21ecc3b88c010bbe12cc2fa93350c3d4f1e3d99082a487490c312531ba63618923dfc68b0f7d4f1625a92b10d864f046cc8509034607829e0c1090c49490617a8675066545263b88af099eb0bd48a447bf87c212cc23785932482192c926807119e914b617a86530d1615dc96686750f7e14b432751498ca61494268914910a719dc4294cf58ca60f8423785930b36192431e805519e94eee0848cd105d14dd610a9373a6ea44ca942d2850cfd1cf630d86250bea0b649b9428d8ae2162c1e6846f0c36189405385f505b2177c39e828ca77303fc30f53b7841e2bc47018304a76b12d42b553b18c9a0d9a9d7c5f5266a18729d6c4b30c354e1e25a861aa6f319943584b238f624de435d92a3157a30e435d938d088a30dc61a857114c62c8c9c38c3a986f41ac61a857114c630dc591939f842a198c97b512d8bea44b29c3c21505da1994180874f0f5e1ac49c1c5f50bbd4de63d88c330d864a8c3d88c33187a2af45318c3926f2141c61d5379986a08542b886790cb245f48a15373a73e177a951c835111e11528f8c5f5231f0b6430f516185da0c0289fd2cd0b7a187c78287d29123035c44848358066008441a488f81d2035c44750838aea17dc2ef504f8d7e186a678cdb10c3a0b1408682e8913712ec30d4897892603aa44ad1f104ed224635f80e9111f0ba49ca483587920eec67847b18d1611141b48ddd275a1ec435d906b271a4abc96a8d910c6e18c432985310d620d742fa9383111e225444b8835112215c432e85c5209e177a3d8d3ad089e11449c98369014a1ec484181a326e60da4052888b26f121669c1861e8f634eb4052836927261144138918f089e1ec434583691bba225c6339161096a4a8a3d8d3ad014a0da49c9845104e2463c22787b1096a1b0c9cb913f256218e4318853106ba068c8b081e100da226c42c851f03260cc49a4806110651ec6138826f04ca113c2289393014a1114634888b158e319432c80eb006a45849c38531071613143248b3124ba0bb463085710f62359a9d6c3690d164ebc35d92af25aa36441c786370a620d749d68c32a75f1a2c1b48ddd088a4ec461c8c3b177e1a2c1b48ddd186630f49cb86390ca60d7c61a836d0ae24ebc36187d10fb61ecc3b885df074a17d416c862105460a9c26093b380aa02d29d8c44504ca1a2c1b48ddd187230ec34583691bba30cc61e93970ca630d46b387b526264ebe8be867ca75b02949758455004e03ac6ca84c1054e353495853ab8b8a45629d4c02101694c561ba9314a74f082415153a587924e8c22a801f03f6035c05a82a8a7470f242c053a182c214929cfc7570f714e7632c8d42a2d715dc2ca8593043e0eec8b58454a7374c9422a539985b2350a9cbc6c31b214e5624384930c414e4e26c81a50a614e462438454a71b0e3433886b4a7171a2c17a8e1ea7130f042478454a70f14c432691faa70b124c3065383814a124c16a8e1a972306a45c8538180c221c29bdc3690d164dea9bfcd9526da0874151537b88be2eac15353799b2a386c9b682a3054e07e422f835f05aa187a9bac2ed25094dce1b484b50d864ac46c886390c620d7c9b9806d00de034407081e1073e064c19953739b2a386c9b8c2d50c414db66ca803501620a9a70dcd951c3603aa9acd35927b14dae2bb93698ce6193a9b3d32327b136463458d90a6b71a1c9ad4a258bae172c5125363a5fa19fa889c0a5006a04ec8895361826e03329afd3d9095211ba9aec0e7073d4d6e337864ea6b30f242c953578a0604ea9aac1351f6535a632c8d68a6870f7c9a1811f09c14d4e35d8d82a69f0dbc93a534d8d72465a9a5c06110f121560308854a6930dd493a534580c221da9a1c3df09c2146409d529d834a09c41b484cb22c200d405783eb08de1384086929ca6830da4137932d197e1ad49ec835907220eec72780af097211ba99fc1d107394cf6083808ca67300c40108140a66f04c4181532d804e4cb299ac2d90751350e6a1867ea6670d146fb532f8cc20dd4353532d81c64f62995c3c927b14ca698391b70cf94c9e9ec932587920eec2c951f1858647c2991c4930c354c868d486a6a63f0f8489c531d839e04940d45317a50a1a0298ad1ab1d71413e82787b4a61f124c8d693d8a61b143c09f530587160cc297fc50f25fd4c063da919b06094bfe1e380310ca21a2c33484fb235a0bd40b452fda57a1f4297dc66f197d)))) (q (q (ReplayFast.packedGroup 6 0x132c29893930346038c53a885919ea0d1c2228757102717ac8278815102608542c587d10d0219fc9d586590ba2306c8358c208b17132c2c548138ae2132c4098a5f0ba21a043e887a5236a1ecc2c485871ace177c1068217079a0f3c15d84e10e9604c439c830305e21b323abc28d099614c49c981a301c629d442c8cf50bd6132c29881a3209e2a0460c87570feb083c50e47578eae189c31592848eaf132c2228a670b9632548358c9b0cb219fc3e887db236a1ecc3ab83050bbe0b6409885f50fea187a533c6810fb61d5c16d8a1c90b3132c6398a668b171e948da858b10b20c12533cc470ae2299c10a84ff17ea17448a18629262d29d614684cb0a624e4c0d18d83195e132c2988cf50bd6068c53a904f8d86386e25a92b10a2a4f040f04a758caa1a2c5208ab30ba2386c53a8ae69c3715c433e87d10f4a162410889a09b0731cc5604d7185060ea253ac6bb14e933d62f583df268612cc270805308dd32be27e8ade98e7170422a8033004e008428a91128b83035c24385c1256121661e6813109c1038e071828d099614c49c9844f08a217b432a939706d2068c26580a518e64a746ca936d26f60bec42c835e98e700649a1938098df0bd41c4835e98b70bb498b40e38bda0a3432a939701c63132459cca72106327a071c28d0caa17b49cb80e3178217b414686551b221aec9cb88b3189d2c9e249861e91674d2459340e38caa17b49cb8bc10bda19546c886bb272e313c9c9865905ea19541b484cb0d16029462d86752716193c22a857f01c6035c01a88b3186e4e641554c5b85ea0da43458c5b274a3bba62dc2f50d1609c49d18eee986f132c448c05d00b213821adc5e910690a361ad8c5b18de30dc146835b0bd6224462a4c6f986e17ac14686bf0ca2364261ec5e9209d30de1ad8b7b051a039c22c917f25fd2e465c88276851b30dc35d835b195e33d461b835b187a31bc1464951a562264c2498950851b1aec9c6906b187a17ac4a885f50926182414683911b0525462f586bb12a231ca36dc6db0cf530de1ad8c371b1235c259cc5e90d862ce26c4c5e9090e451c9ac4d7186b630dc6c48e1b1ae2317270dc5e922fe15dc89f859309260f6c9ec4d719ae20d6c222865918b234b669690829b1317a49928458986f0d6c5e2835b18ba36242b8835b1c3629bc3618445186e17ac6b886590cfe1f443ed87b3266939562fa82d90c4135c61ad8c5e986f1b0c8bf844516f61164074849300660f1c1e48c5f0cb235c462c867f0fa21f6c3d987711ace0ea41d3826505b20db49ca86990d3a4e2c61b4e1b86b631526d9c2f506cd36a672a914a9b130d6c62b4b399672223a6b8d0830b8a489267ac35b158932be2f4888f06d231bc5bd845901ce32fc9ca803107920eec32081a91e061662447c5e9111d260e10a8213130531ce9ec83bb0bd61aec99680a51ab60e3c1c880eb09724e3c3104c6f8bd61aec1ad932d0d1602941b48d9125d64abc96a8631071e4d0470d4c3da5f62dea61bc35f0c82090c2e14b918af64a2a59cc653272d29be2438a6e93274f644c98d388f4f1e9c3b74b3580ba0fda352c5f70cbe1a92591c2ed0f9236a2531c211228522464488a6314df12d45bd4a639122298c5bd488f906a223c9ec4a63a56222449ec8993258d29269219384932700848e34951890e4c8a435c6410c9616e2296c1a917220d8a1adc52d0d2a1a642f685e90bd621ac835938d06b625445388acd18da31cc59b8c77042a198c97c4951957a30dc61d486b8a5a17ac61c895110d614b42f585e9186a264c2f58c3b177e15c42f589f9042a17ac16d87570f56162461985d50a3a2fc24a8c86b0a5a17ac2f48993186a30f432c82150ae2450c2e88bf11866147c33f89510fa204d495e49938bda17ac531486b8a5a17ac55e4665820a41721adc68b0cca465c97886b108aa45ec1e3853106b6193a3d8c21313251cf600f87968a5b1a2c29686bb195e2c8c29686bb19ea4e3483587b10e7a29c46368c73166e08548b093cd0e9d1cf635d8b350f4618242fa938d20d6113c345873d051b02942228a4914de0a3425984b910d603aa59ac1a3072214c431f86b4851b0a346358b3518dd0a362b882150bbe37941464b358aea177c6c487b494df29b45398a6f0ae24eac6b885de94932ce45248b33166a17142b882150cb6450a67ac52d0f4617d435d906b0f621a2c2228a3d159a2b2c2ba85df0f6a1e9c67a8caf159133d68358acb1fb62672657c65314eb1a7c33787bf9e7a0d4c35a456f8ade196c97b47a38d761a2c6ad86b10c7e18c46c285308e7b465c6ee83531e7914b659193c516461cf405287b127261efc345852d178e3194222844f14d631a405284510f46117489c8c6321061ee452cd149140d1e8e43587a292b74e0c30e47a38ed21afc329904f0c4a490c90c860d08de199c1f6803509a245a2296cbc70e7a2b1c6348c670f622c8c05293930f7e1a2c296934919ea2cda296c0a50f622c8c9c987bf10d611442228769041214b434b87a308ba164c2bb86590cfe1f449e38c628f47189416c87570fb619f460085d7140d1da62cd859507da36ca296c4510ed21ed48cd931322c219f45988c010a5a172c6314769888a194c34580a52106222c6318577259a164c02e84d10ce646c239ecb230f621a2c22293af096a1b0c3b48ddd0a42) (q (ReplayFast.packedGroup 6 0xf642704a638ae2298a3f1c6590fc51ea63d4858894c7174c531535f8bd611ba9aec0f909414d6635d86b4a6af1aec300906b0c3a2d6430d481f8d761aca3d4c7a9103d4d1635d91e6a687174c4da53418b8a174c50f4b238cba2c8a8d2c6bb23494cde3d984451acd262617a89891fb94cd619d87788f6308543d845e38426178a996c2fd12a1269e02c89a68f631ec4522532386721a128d4d1a922c14c7e2f58ddc9d7f084c75f4e878d163a1c4a853018422235a75fd1611d7e3aca97fc21524c7498c75952fb9c060c0a97cc22f0b514bde00f802f02810a9603882a4a5e3014c0a052eb85a6479296ac593258f01741104d838d16360a958c67f227a1a9a957c0e709854a8e2488b7aa53b134c327528b888a0f342335285a252164a8e7d1cf07e537b68ba8ded06c14a0e2488454a32f15dc8cb52258c0e12b430d4ecd8ce63b328e5ce6123770b4c121473983e21b3439c874aa36f07dc6c245978aee165a8cbc4111cc145ae2f492cca2b317a42ca513f82c2210a898c01f00660fca429c65310a544b689685cb0b9a27aa896cc050bae282a889c2ed0cba0c3a576c65b15d9417616d83a4a09f0bec1af4e1b8cb2197432d8b4e9c170d841b180a305f5364605080a306c50bee17d82fd006936269af846c9b0b0b0c13b4d8386be1e1c32744478ca617a42234d7187d234b61dd845499eb19647644c4b8ca61a2c17d857b0c9d18b6262862d189532be2f48ddc993b083c1804c9785ea382a639c5ef263d312e99b84e098930bd41c68360983b0bd41c6835e97b7083c8b04b918d724de253bc67d0f47450c3e8862b250517063149262851b0a343d1932d0b8229da5a2c13116734bf43404a8986da1b6a53bc0e319021e8e14687a30d86132c29881a3272631cc2f58e1a8f4729dc3d14a858bda36423d1c0e30f46312a4bac5e90b352166243939a8f470a3426585310caa17ac3d1866f12e9208e75f8df88f471e8c071828d099614c49c98823099633d49a2844f08a202945ed8ca51946325c60e86590ba219ec3e891b5150a13840988858950b114426586550d1602941e683eb006a0bec0f58c9d111e4d245a2485995c617ac0d18859060a0da46ca929d274d208e26585eb07d2208c27047a381c60a34265853119ea4d1422785eb0346029425c80eb150a18243d14a85851a132c22e80e30a620294228939315123294265845d09c204c467a9345014a113c22f84510bd6140c09d8c3716722162414c68b105121666518ae3192e21645424b3986d24a741544a898996138428184cb0a6233d49a285eb272604ec61b8768950f41cc541d0810d4641f253bc5010519038e146850101c529d610a82131315299e09a93148b170b1430e40e3851a038c996858b0b8314542e08459006600c401083c72225223e33a857f0c9d162e2c580e319051d5e10a82131321162e071888f16f60a343ab858b01c62b4a4c9c07b02dd26263c1835e92a345d41b082cd04ed22ce074935c911f0a342c580e30b822b4a42cc659042a4d8a409c5d113ad178e10a89888b8317ac32a85e28b17038c146858b0b822dea2c5c0e3051a19542f5858b0bc71b0c6c888128b170a342f5858b0ae2038c32a85e30d7641ac9c68d9114ee2cf49cf8c7e8bc715c46428659011e284a2c5c0e3265a0a342c5845900620f1c01080330a06444a2e0c0e70b8230fa2c5c28d0caa17ac2f18d910d861aec2c54835860a46dc8ac458b888a162c63e865907d21c6c6968c7e90530bd477748138bd629bc95889930eaf039c2e045e3851a17ac2f1858b0eae2f4c63e86c314de4f2a3abc5eb111e0fa46c488350d2e11bc9ec80e901ae039c5c880b3003a14b22f1c5eb0d76223c63e8a6f12a1162e6458b391909038e14684cb0a62068c9c9858b1026162c07185e9051a132c2989393014a114422783e909c2178c4148a750eae2b922f1c28d0b16178c071482388de014c9ab45e3899614c467a844f08a217a49c98655014a299c2f483e9099613843ab81310e36111454385e32602327c2ba85df189222ca2f1c20f1441162e071828d099614c49c980a5088a162c228844f104632bc2f483e9099613843ab81310a62195442c89750e362a0c3e8867f0cb2178a541c71b236a1ecc1828a8921062a0c1078a1e95132a241078a22995f132c67a85e90caa299e9cb938114e9208e26583e90e3613842988cf5089e11442f49393014a1114411875715c2299c2ba87d10f66420c2ef8ae7189317d43d148238bd219549cb882314e9162e14684cb0a62068c9c98c73271217a4222858b106a4a8c22a86bb090e124c627913f1891162e2f48655088a36442c586bb189e312632c8d2d189129d62f481a306d24a749bf4a6795c246ec55949758d161aec6c286b490b318f432b8dbb102b19fc10492fc8eaf12d495891cb08dd1c6e2f491388bc7196c650458b8bd24b3410e916a836f15ec10e859481c70a34071875709964e4c29881a310b206dc4098815150e2f7410a858b0eda2bc451041b7899614c40d18199088a2f945458c51193217ac36184b5256214544ba81e1026a042431085f5036e0c141078a28836f1d3c3a891b50f5e1c6c3b685e31ae206da42cc81315ca20562f5904e902731cc6264757851a132c29893930346038c53a885919ea0d1c2228757102613f45ec4757851a) (ReplayFast.packedGroup 6 0xc3a78ed09b1e663c7284dd09b04a6093c850509ba136096485d46838d060d12793c25b049a3c9aa67c1f51a694d8626582f5034a4d8253bc65914ed533632a8b918d121a7a387cb9116b21c3aa65d415077601e2825d04b1f1553262f7859aa98f117c0298dd88247047c0918530a8e312d423350f381460b3ca385053a1e6168c85e4be9857a08e25afc09b0132414a586cbe916be0de4586508589064212a62c0ef0101530e167827c9b03198c1178d80a98348ac88d4d979b2e06c4682504b8362412aa5fca29135208544c84a95841e08445744a4da97e2a541078a4ca97f084c1088a34a97b097c04254bb807a01faa3fc25328fd52e61248245063e46faa5bc03900fd52d62438d2ca3df1114297434d803a52d2179c2f306993f5615a91ef1fa952d601883f4a7af00cc01893d699c3041c67054b3809e089c11094b18be2164aa57c1fd0596090aa56cd59080652ae00780150fc90c4e032806706251e8e16982488b831e8c31385c08f471e8c33d54a988e61282114c05d04514b9e20886730aee1c6c8b583e725ce16fa80bc57d082616fa7c2d017050a3e12a53c05d283152960368e0b024a00d2a51c5a50b4243fa7e4c2b11f91494e0e380a10216494a368c3af00921b42184c063061152860e18f48a93f028c16580eaa93b11ec1d98400a93707240bd81e2a933070c0aa5491a9221db2a4bc0f5010152561778cf4a92719a4432548d86de5232a48c75d2919523e176946ca91b0bbc1a6430f85e60c3aa45c19923d5446620f9118a91313442a884faa90f05b4789548580de01b489cc64b0c7a0cca316d1b505de18b43174d8185e60dbc187488b9b020cda438c06110e213fc4454b7b8bd20f9489c4a6f96f617ac5378d38a90717b434b8613055547f61678e8923f949762da93e89fab0ad47ea4387837a0e1a66ec53919b90e3e35d838e888f1a1c2234dbb8be64972078c5ef1b75010e0788042836f17c40db423180ce08c2232c10108c91fe616087f88dff027437f526980ca49a2a40c429007e01faa3fc7290dd201f40028234a4430264910547d896a1152a3dc04f23614b6696c9306a8f31af42a3856aa8d31af4a3454778bd251d69ab8758a8e7016c1f9547182164bb26c6cd8d0cf551be177946d826a3b2245bc607116d152e2a58cbea8d70b2472d54698a8615aa97dd2fb28114c6e98d861aa8cf01448ee5465813e029423654638142029429a546182ca0ccaa2fd3ed27ed51763268dbea8b70bbc1b891aaa8b31054a2bc6031cc15156302861ea8a718fc320812ea8a315e41ee85929773166c2ca857907e52ede5db85f7177149f606d927ca89f192c31e8330a89b16cc327491786e2245aa25c1d90739512633a85be97df2fbc153520f8cea133c9075447a3da16ec5f7c60504f92eb65d68beea88b09d413e80d501d20b3c261861ea88715ec8ac529d8cee4a72a20d3e70c4150fe15482ab05ca09f2990c37126424c0aa1ec3210c9d0a261338288a87717345db4edf8a82366237bcedf1e0d08ae389822b0ded50b6177942ca80b083ca0254398aba13ea979c67325e550de05080a322e950d61b8905ca8674f9c30f5419814a5062a18c1d906c150be34b861c964f12a459354218d125082a16c371069950ae0c48344a853033c06d82e8a84f11542bc8dd2a84b0cbc89f8344a847175c2e58a2ea8434fb48a8c4d122a10e0e1c18532a83f0d6c22a52af81a64aba5eac05d0b25263e9f38bd4845708ac4c782830e214b5632581f925a950760e7812502d1506e0e891c49a9700bc6a55419877600d266ec47d19b9505e166827ca82b4f6c03c51aba3560c02a09c32f03060cdaa08c161237a36fca07c2d10489503616a860ca817125420b4bad975a0dbc5a9540986e20e9aa02d05d1c064c0a45dc8bb1e0d500666091f30c3d4ffe9418534a7fb190490482fa9e5f018479787fea7df18949f7861ca7f719dc6f653cf8cea483e9f6864e96234f3c5884c2b86e22bca4e1cc2b0b9a27da4d6c9c3135a26ba797cf2f1e36483c84c4261841e09829fcc421085a3cea275c4eb22d14fde33b92f2a7db0bdc9f6492780ae249a9fac3170c9d4fc627984e70c9d4f9e06a80d70c193cbe9f38f2ea7df123426153ed85f200d29f5c48b0985270e1ba837913854fa61698244a383470403c52b18cb24ac2362c6590d894aa603392a896c70d140a74b1196c60de458853e784b2093479153e39e82439c12990c8a7c319dc26a82f90c9d4f7e2e5899a90873e3c2ae81d7108546f633b91bca7bb05841964dc79b8e14921a5c371069524be1b7892e9e5f42dc9078f2ea7af0bfc1df53d580b605029e7c37506e22c029e6c1671b854f2e09081230c9d4f2624c849725d14f1e17c832ea74b4e9485b82571e5d0f2e26983caa78b0bbc1768af8a78321949dbc7fb0b9a218a8d4d1a9265d4ebe510822f193d4e9e26c85308a9315240b384fa95db19ec33e8aec965b0dbc59653a584aa097c791444d88d634e42269166a73f19cc2dd4a77842a29da9cdc0d501a60e7a9cbc3450665393e25784c11c9d177e2b885dea72b0b1c1cf538f871a1d629c2c38d19114e0e33a85baa7030dd41d2537f8a8e41aa9bdc33b0d094de691586a6871f0e3c30486b2896f148419d44a7896e129c07545c18b8216229b6c6730c9e3bd62be8ef4a6c7))) (q (ReplayFast.packedGroup 6 0x54a430a806308ba007c00d803700ba34cc7678ebd0e0e0aa4077847f04fa06e40d5838b05823a3a513c651144e10ac67383450326378a673ca27197310ac73d4a27a9da106431a86310c721a6c17385ed144e3b146798d7f0c2a53bc0258091009a16e41548e932a2e06041994a278ca21074513833d1cde013466b4a27883a53b420c86350c6218e434d85ed144e3aac6718ce10c2a3c84a77804b030216e41998e930551289e183888129da0b940268ceb0c2a1c1c5138cad02ba32e2656c651068a335a513ccf70ca619441488299199e331c2c28e9d19ce177451385d719593a7622f93889aff1944a7a4d57a9da06e4a94804b05ce0b9413f8cdf1d4213c4720815f1bce054c7a483071aae536c0c38dd09a7700cc0108e9e82bf036432986350c62194432a8d871afe18548a683f129ba54a42dd84b5003e016c292824302be34ea720c6510caa05ac1a28dc91ce6159c2924de78e161e6438286d7009a53b420c827f25a2379c14882992a5239046ff8e99007a07c412e861509d2086c7518e9d0b8e1fe46e881cb1d014b4638286f10f6d379e32986350c621a6c328865505ce17b413f8d211a5645341f894dd0c2a16ec25a805d0a4a1bbe37782a8997305ac0dc804d1bce054c65c8d33085632d26f3ccbd0856363a65cc3cd009a53b420c82e704fe1c143788cb90f6e33ac66181dd08ad32e638286f101ce036403882e50bda09fc237846d0f6e0f046618795038e39aa377d4af060e3a4c0dc816b0146057c6f394dd00b632e467d86ef1a75379e6908cdf1afe1bbe3db86ef02a5057e0dc86310c7213a40af8a3103260cc20afc131032e0c6468280411bce330c6ef8dcd00c603bc24292d0809b0b9420c94ed05ce17b434d804b29de0aa402695171ce5013604680210036024431a86310c2a1c1c660815f0b7652bc0468091003a013402586310c72545c0c883311cbe365c6a754ed883253b4213842919e6545c73d54ed8832549c02594ed2a523a842168cdeaa53015ca6e54ed893a53b4210842d19c5549e34985ed093a186c20c86530c721a6c32a82e705ca54a41f8952708d60aa439383bb09264f0c1fb801f2a5609f2a96c6350c6218e434d8071092e0ee4a6e80eb23e6007ca23952b9e660a32a94c4191d4210b466f95171cd9549e329865507e2017423583bb07ed54960b581e12a470d146e44e39857638e2a90d3e3214e43241278f40a7c74f8c12b82511e354f8e84c825d1e4512de25b8684a74b0d940e8835ea43b4e949f14917922e2462830d061243a3c4a82cd2d504453c0612882571e3d3bfe780905904ae3bfa780c25d04a23c02a8fc65f05e154762ae838301d53c860ca8ce09e3b143c19d4f158256069a76dcf1d1e423b6c78a551b848a0cda615c3751855546659d8b8906de2f3a991c9991306277a790cf1d04b609741288f208cd719ac9914f4b8846106c7a55517820a06540485515820a3fbe028808c84530fdc01982288cdb15dc300906b0cda3fba9b4c4c926d1544e27e81e6aa23029405180a106ce193429a488d8bde544243fc87f1d6e2232440c0a1014a20bc4408eb7113954461f49464a9830d141984da1a9823682a86c6bb2a19543e2f5861aaa1b17ac9d643838d12037406c80a501420e0aa85c0a5014214caa84c2b924d13efe14282831f7d541e12185baa5f705b47e5504985de4bea7d7c4251f853e1e7c3904903623eba84bc1351f5d3b6e12b825f04ba425a015c09f0036028c01582a11db6089aa81c2f5286d4a7e05180a105ea0d9278cd29f1f2d3b6e04f80a30be2540a76cc0d9073d3b5e76c8f191dae0a0476d4f1985060a1478c55058a1e4cd2a81c369054d3f363208fcca43f3d6c2c28f669e57028c050838d1b653c5690f8f149e2f137c1fb45f98f8617e47e94ed99db23c5c1438f2a8ed317bc3b4550189661a5c34e94ff87c211bc2cd9219139d4bf62e9821325fa19f2a7ec03300620bfaa7dc5ef0b25200e1f4880301e149e68a58da90f5618a493c54318ba650c2367c6870d9d53e61b48e0b04e2413a705c035034a382a92dc5f107de496aa7bc2a901fe02d29bcc57b043a03c2181c55114310bc61b89379281104ce1788133060552461b89491281153b667994f71d892e7e5cf87b69dd710ac21684251d3253b4755491b8caa246a518c1cb0c6a18c477594fb01d61054a7c8a30a9f718d431882d105aa16ea518c6310c6e28c2a7cc7210b7153de2118eb082a3044c0a854f5867a39eaa79c4611a7d2cfe4d08adf0422290253ac05d167e0fda3faca750fea2a02a78c62b060153be329804f044e07dc111869b0d32012c3ad82a6898f0ec400bc4c7002d53b602e94dca9d7118c69f54e983823d22a73c0f7290153960fb94a6a9c7194432a8c08a9c30a342974d8d8cba3632a6fc559197d537632986551199536e328833f1cd9047631c869b286e0472a6cc6050b75535e84d861aa9ab12fc3124fd581f23f5297cc675066d40a627d84ff23e53f6633192f88d7317a435c8c3d0e1e1872398c7a31fb21872293d0c920520c2c87a42618e6209821e3c3c70a4e4f62a69cefb0a5d53467448276a8d708542e04b07803e2c1aa2fc4e90b7950c610985c0a17717c42ca50a1a8be00d284dc49928d51b7e337855b0d690c3e1bc865d0b9a0c3c36f867c9e67074ca18430f845e) (q (ReplayFast.packedGroup 6 0x16e42cf8e8b1192086c25688369b3734dc31886930c6e071c0e581cd0a621acc68e8d2f0d4632421e8c15717fa1e341e8827f1adf03bc18843d18ca219540b583451c7a1b5c739816d07a235da6abc651068a3462677c3451cd91e360c3827f1a1203bc02683af02d60c421d7c6512665061e14c81871ade0ebc20c84292a5237fa1d7cd6f00e2061c6ab8299052237bc04d809f17fa018c0ab865505ca33ac6a2803b19de007c05880571bfe0ebc24b909b24ba38446a68e0d1bd6379c0dc8477056e49421d7cdef1c2a4e2423c8e05075e1e32677c2991c2235bc0388187093a355c14c809f17fa055c34985ed19de186c23b909b1c1935be0c3849d1aae0a6403981571c02108c7088d6f0886362e329865529c6300c6bdc5d313d535be21184750532015c677c6550942050c3c78d450dce00ec6f3478da95217743c693f3089510be146849a830f355c14c82911bde027c5fe82e504fe382430a8187009a385415d8cef1c02120c2174cef85320a446f7809f0c721a6c31b8cee9aaf0a641488def013e2ff431c869b0c6e0b9c172827f017a02fc07b8e090c2a013470a94eb085e33be03884890e0e3a743ca8e5d038e4e94702852f1bf635bc6cd442f9bfe185470a8e110c6a18c43498e010b720eb470c859f085e1dec3c0806f048a4a643cc879503da1d2c2ff86b11c1a0d1c35192231bf52ff61728bfd01de36e49848d0497fb0134677865104fe34145fe831099ef016c0a14cef853236e2675c05302852ff60b595228a7b1a8c5fe421b8ca6194410d8c2913e2174c611442f8caa384470a8deb0b42095c5054187809a185432986350c621954172818707e210bc2dc853d048a4b747088e151c0237ac15f8257210914f63298655003e14f248dc2bf04ae500a41bc6530d360b9c2f68d952786027c41b4187809a17b413f84b308c6355c1478e111a1200e43db86f30dce379a0abc65102ae4b240ab8dc9030e195409f46f182d604fa0c2cd770c6218e41988e690486387412781ef0815055e0118029005e18c431c86510c6e0b9c1728157068a1bc4677812f1aee061407581d1066239a4121891b061638720c2c6f1030a19440ab83450dae194c7eb8df702be39cc07b8031003a195467583f71cda3a4473d4cef8ca2055c1a28dc90392055c17381e08de306143288157068a1b5c173816d1aee14ec6e4415f8ca20d140268e7b04ba057c0b68d771b920f460e492b482bf194c47488df0b0a10ec73641578ca63f5c31c863707a2055c09781c71b720b9401783d10c7218dc0ab812f03a218c4328818500e6071c0cb833d066e09142ce830703a605ac088803d02be185402686f10dc6289e041825d1bc51bc60dc87030f0a052c6c98d7b0ff2362a0afc02f07a218e431b8157025e07443188651030a01cc0e38197067a0cdc18381d3037205ac08886930caa17b4518856b0de2371c20c815f00fe3a346c346f1a4ba186a0afc3d10c7218dc0ab812f030a071c0e9841902bd0f460ad863705ca008c0148d950de218c434982e70bda289c1e8861a99d7061401e84710832336e4db807e997b1e442504a3181ee1c9e6ed81931ce51bc601180290c6218dc38387e102b613ea36bc651068a353a0c2c2e7003a39040c2801d0a1a023210dc21b0b42168c75a421b9c66167c712418585ce0b9410d8ceb009a330c30a8cf719e639bc3298fd7198e00747208031004600a431886930ca219543ca8cef0d6206141fb8cdf0b0a309c61289ef0d46173466d8a31184506160ac8023005218c431c84ad1cba0cc40c2872684371954329821b003a00c41fb8cc305ce39040c387268437330c24e82e7003a39047378159197a019418386531fae331c0b58111004600a401786930bda09fc66f804919e6186c2c2909b19de070c0a587050de21b5c6728cb50522333c04d81f10d92086c1d6825119c649746654e6f8ca20cf466b4e41a48e32b20afc6531fae390401e815e9c8303dc3298fd71cde1bb43c88e411bbd39be6f38de29c8311dc2504de78ca201fc040816b04ba4cca513c023005218e4349863722ba075c0e9812e8e4f18e431b851f0392071c09746efa632128228fc1e10a3e079a0c0c6310c721944197834502ba0cda0afc03b1a890136173841929da289c026815f1d8a3a6475584251fde33aa0afd4ed144e01340af84190c6a18c431c869b0bda18542dc86ef1d423a542128cdf2a2e3384025818119ce0cca377c635009a18c430a85b929da289c0af84190ca61a6c328865505ce17b439383f1239a12a423184b50dde0d146738d5701464f0c0ae84190c6218e432886550c6e0cdc5ac8dc69aaf194c34d8655055234ec59a4ce79d263a2c15446ef9cde39ec2128cd682bf194419e8d7f1cde39b47398425239a335a026ca27083218d4318865105ca013430a815f067a39b4a6e914d003e541a026cce71102013451394ed0832194c34d86930caa0b9c17285ed0c3633ac74c8eeb07e254a4154952d08d5057e4408a2708320b943838d5705ca22043838615009a289c20c86350c621a6c17385ed04fe057c66f8cad29ba45340b0805d0dde16ea0afc2e511021c1c67381b9060e013451394ed08320b9c172827f02ce39040af8de702a53a7e1a28dbe99cf013451394ed0832194c34d865505ca17b413f8ea11d8a33cc6bf83f129ba) (ReplayFast.packedGroup 6 0xabc140898d0e95116e0e181bf1eaa3d5c7ac845b1a1a3b4a6d2d23519d612f439b8f690b3a366e2038d97884a3dc26c5c4351ed935fe7b18bed1eb535be2d08f709acb004c00a92c3242a08d26b1c77f0f0245b490392c3002208d26b0c06b020a03aa6aec4230abe3db26abc09b05724a3a6a9c3bf1c4d351e7b1831d1ea9350620d8f6700a2106465691dc9a7b168c7b84d0d9a4e3d8407c8259007a020437192351a1a3d7464e8d409a1b349c7b080f904b200f404086eb0e8e1b8c91a8d0d0b3a34f46a0cf73092652747b54d3d9ec2096407c82b51d260b841408f5e9a1b4df47b584931a1a3dca69dc1031c923b4c6938259007a34ba69bc1cb280d34ce00e8e209a5f03dc0404d2b875a349c23a84010ef61c7c7784d278846106c7698d218e923d9a68ec31d1ec534362118483080d1cf639e808c99ff020c12b825d1eba3f8c7ad43c789220f1a675c3191ec5339e04d9294999309547b84cbd927e3dc2656c1951ec5327607c82bf04a6108c8424bfd88ba52d25ebcf59175b07347b74b4f88ba3d9a57dc0bb0b420954948872d0f3e2d3c2ee8afb1ed52d760818f58969f2d84577c483090a3da43f2c4e91edd09e62d082550efa026c04c800d1ebe3d5c577835d059a09fc13c477d8562019c3f280c7254207b40f98f5b04fe3d7c1498e130efa0d644a8491b8b4228f448d4afb84aa06e457d849d086e2c367248f58886f123c03885a104aa38d47af81f325222bbc92482810dc63d6c9c4845d1ece346c21b8ed295f73db449f8f6922fe2c3457d8f64961b07140de8f6f0a563d5a57dcf6d127e3da457d8f57037606fc585cf5515fb13e47b74afb8b4203242958f6f03863d540928e5f1ebe4a4465e872c947b00040068cc8946302742399402944f245c7b1440d9ec63d6c2068f58927f167c2108475080e24be944878f26b9247e0c18f62922f3d640b8817b024a3d5c0df81bd1ede3d94726939b0a8e079247cc183283909467b882511eb62f5c7b1417f82fe3d8a464c5a5075a120c2044837a0ba380c64e4801899240a23c6d28d17c91c9e5e4837117011bd65868ba706de2d3a36bcb4d17ce0dbc5d146658cca2c2c1bc8b5c8ccb0dd41b88afa8a772c341ba837115f90f4627783d08a3f128c497893e8947245c48f44a196222eb21e8c4e50c9d0ebe28583118a1a0d1216ec3692749086e10d828505023dea10dcf7705063fda0c9c04d268d061e9f68dbe830323e409a8a3c82f31aec36f4157a0963eca026c04d02ae32b46618193009a335c0abc6530ca217b40ab833d1b9206443a4866514ae33843cd83af0dea35fc70e846f0b0a09444ff415782ae194c32a85ed1b9205e46fb81910e9233843cd86f51cf611bc2c28c3482f318c431c83a3009e057c0bc833282ef103ca2b415f8ca60b720abc651032a0d12026c1570ca20cf40268319030e0c1c1a2816b02be0a440bb803d1b8236f412781b524921b8c0c0404d830e19440ab833d060e0d140b58177007a060c0c68dcd1a8235ac0e08113029645b4374804d144d061e328815703260d120c2c09b2a11055e0af817702ae19541738dc919d6061436b853b1aee079410d84bb030d086e0b68e7301ee086a0c2cdc902fa19540ab815f1b9233ac1488e3b02d605dc17382e50622159c0268e7b03ce455c6c581cb1b4a12cc0c2801f01690c466a78d7703e2026c0b5806304fe39cc518821b03ce455c0dc81cd0396369473b8e6908ee0ae491787d48437158473b847704361e2c251421b9cee070c3818f48830f194c32a84b51cf60fc47488e6c83030134041415f82be34646ab81931a09057e0af80f7009a2324173865102d60d1432a9525027e1b5c0b68dc9039235da0afc1770ca219540c0816b068a39cc09f815f0dad060602686510caa0b9c0c08345030e04fc36b4181809a05dc0ab865504fe06040a1805b1ade194c32a8d211a6609742c28a08830301342f6869b02ee0824154806302ae18c431c869305ce0b940c08d5d19f6185404b80ef296e358c6b286e304ba35045d286b11ac2121410d8d3d037e1e8416082bf1aa6351c0e5922300de393c0f3421b8d2618c45d286b11cbe455c91c84bb13ed0606026865105ce1c9c0c3833d032606046c58de283031a6c10d86150c6a18c42f684350b72339c0c081d11b2d086e30a804d0bda1a6c0bb82090552028c31a86310caa0b9c17287070b72339c10d84ad2786200412e824f1c5d086e31a86310b72195410d8c051d9e3ac42d28e2e830f346473d81b11b1637246d281c70a3d05de02683d101ee061c3c6865302ee2ff417283111aae05ac41b8d2129021bb43c884a108e211dc23a8d2f1f5a396a41bc5ed07a20c4424e86930c36061c3c6865300ba089c0fa8d0d0bda0f4424e8655051e34ec1fc846b004a355c0b580f702ee2ff417382e5092634cc36588371cba095c67f81b9258a3472677c49308a90c461e8878d0ca605dc5fe815705ce0b9413f83108deb1944677431181ee194432a83110f6e05ac37a83451c7a1b5c3c8816d094235dc23886ca87a301341e848c984fe0c421e8c1870f1a0a3c69d865302ee2ff431b82e705ca0f4469586151a662324693848727224f642598d37038e07342984d378c6a18c438393d30b72086a464c6151a6e0a3c31a8d331a22194c0bb863105ca17746cd87071a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3db47b48f6b014a1c1a70ac2b91ebd36de12994969a270be4094943c97af0b24976491b82fa4ad23f6c37b1ec51ef61858d1317d101f69038f8880ef2eb403e80771eda1e7e2168f7080fb01dc7b6807d08ee2f5a0ffc4e91ed101f67ac80771eda0edc03e81ff1eba06e452b81c703963b4c7ab8f6501320af4a01840b84ae3dc21dbc0f7175901f65d6859d00fa3da403b8f6d03fe3d7403381b908160edc6f48f6b013a394a205c1ff0f3e3d721dbc59d00fa3da40ff8f5d0372039c07284311ee23d9c12b891b007e3dcc18480991eae07440bc860c80fb01f43de423988362de203ecf5900ee3db423a81ff1eba295c0e381cb1da63d5c7b280f70f8901de5d68f7103fe3d7412b8f590392071c0e58f551eae3d9418580770fda102c385916d000a481c374807d0b3a2fa203bc23901ea3d8403b86151ee508e611c81ff1eba095c0dc83b71ed2168c21294ad0f3f0af471043b783fe3d7412b8e1d1ede08e40dc83b71ed602743cf8f651cca4b5c6db8e0789e23d526dbc2bd061608cc0089264876f10d41db491b84ae0afc48d43b7878207fc7ae82571c3a039c0728cfd19f637a48b8859d076e3d9c01f842b01021b8c92492911ebe45fc73584d103463bca1dbc45d271108e60ff8f5d04ae039c70e8f6f090211f47b48f6b078208e420c842b1ece1174a3e92ae847302fc70e8f6f09023da411c86e308fa3dac1e08081006e00fc21a8f6708ba381c9574239a4920edc06581ff1eba36dc2ce9291046a08e47af81ed002238547aa830b1c431e7c7b24e15837203940e78f5704fa0d1c0ce4db797ae11f47b58d2b886a37a2656c0f5175b3d6452b8ed285c70ad4171407d80fa020c07b842b084a3db47b3914d1ed11fb60e481c71eaa1fb47ab479f83963d620ffc79f03fd260630a8f6c83ff38240ff47f999d63d920ffc1ff1ee63d5476980770ff107fe7aa80e503fe090c1838e091da63d640e381cd03963d5c7168f6f1eca34aca4c41ff81a6007c6568ed31eb22eb40fa8f5b007a07f47af809b03fe36dc0dc8f59038e072c7ab83671eca0d2415c89810c2a3dc47b6842d01ee11dc18449819ebe3d6c7b082a105022602695c7050e1a4a6496f8d2b03da07d40fe8f5b1ebe1f5413f828123423d82695c24524ba16747b48f710902109420347f99eb2072c7b281cd1ede071c7ab8db701ca385412282431a5616741838f730fda1c2c3cc87f89c2b3d640e58f65038e3d5c6db81ff03fa3d7c1b3834911b607744e54db781a603946db8f551c4238547128243003e05fe0bf92469c4b36dc6a34e219b6e3d5406980e502d638847699247003e34741214e219b6e3d540728f631c1a0c747f14db781ca38841838e091da6385403b807b1ee63d6470681c7039a07d473f8e2d1ede49742ce8f69293212046db4e2181a60394121801f03ea38840b592471c1a3b4a710ce091c2932b665692469c2b3dc476981b901ca097412f8f5b1ec63d847f1831d06320c1c7aa8f651eb2071c8d08f571c5a0a3c3f68f5f0e0a0d24709d23f033934ae07282451ee249747b48243060e16740dc80d31c26385476984251c3a3dbc2408d1d1eaa34ac2034e1d839a3d6270acf71248e2d440278597243e23a2709c0e5048605747aa8f71060e09142ce81b902a61c348b692df0dd232b476984250106001c2024e0d9eb609747b84db78e1a4b7c20343878eee1dfa03bcf711ec617d407283871eba01dc7aa831d0486092410084f11cc10e1e2d08257070e1ef67aa879f83923d622ffc4f11ed10e1e15f8f59039a072c7b78f65061608e4396879f0ff101de7ac81cb1eca07347b786a3090a3d8c2fa8065070e03dc03b8f6d1ee2356c6db8e0d0f7a4a24203807513ee10d47b4438783963d9416081cd1ede1a8c24281c71eae02640dc80e50db21c04998879f0bfe16741248e93060e0e1c7af4e0d83963d9416081cd1ede1a8c24285ff1b6f039467e8cfb0b3a167c1228db71ed208041e84b61801e3d7c204859d1d252beea57809b1ebd276e1838242886f01c444080eb1c6a0ab416882c71ebe3d747b0809b03e6276c11a80f523fe1cb457d879f085a2d847b685dd086e3daa252c47109123db421680f7094906166de8f6080270c1c039806908ea03dc00986e30dce48d4924818503063d5411b8f5d06323a4c7b28e0d1ebd08de21282570b4608da009c42301ee05aca5e808529763d8412b8f5b1eba07d43e9831d00263d520c2c4751da616749b2401381ee0b14210888100de05ac23a830706320c7c18a82451eca16740e08d171ece06147ad94bb0dc648d438187bb0026052a0c2c1c119fa33ec6a9805d0442044414781851ebd38360e08d569c13295c7ac4d2b8efe45b40a94d21863a1f4a365c1090d95295e7b88103032233840488a571eda10e47ad8f691a563482702c4190856105c1dc8f6693b722042d185a11ed2276c7b94e038692067207ccf7308f203e42ce82ad09e23d5403281c104763d741658f5f1d061e642ff86a30fc908ee0e0806506162284947926525ae004411d48a1801600344504dff974a3d626fdc2ad058a0b1c7ae8f6503e60c2c6f5c23b242a201a6f3caef1ee537367aa83271ec92d766e68b5d1da537362da8f691ee203b401e842504ba02043758dbd0e8e3d846e0c2af05020b826dec1091eb134360b48f548e97) (q (ReplayFast.packedGroup 6 0x167426a80671eaa030c0888cfd19f6070c23b9265013222847ab8f5d0256350215cc38122da1ba421c8ed30e323d7415c8f610862024e0498f66857300bc03b8335058a0ae238cc4391da60e048b686e90e16481c20c80c30e4a1c647b080bf06691c6620c80c308161c64040472584a636dc38cc00504650e060338f5507021c560e187e48703019c7aa811102a90cd60338f5500ca030c088803107020b1416382c31eba3d947af81c101360cd494783b71eda10d420b859d232a103690a8f888703008c0148077035d0d966de93d2857338747b985b50489094601789da835f36f4075417f81860444017926502f70c1c123415b85f24b8209eced30127346c7b840758e3206bc39d871525ae07cc18587d504660b6c1c040678186044401881251eae0264049815b00ea3dcc16482d5059e0b4c7b08f651ebe3d74656834900ce04f47b484f91ede389c7b58fd308fa48c209ec09300ea3dcc1698f5d027a0b3c7af81f30186007406a82c91ec205ec69e823482f7094c0bf8ed2827b024c03a8f73024a3d5c16a8f65059e3d7c1a4815b0222384c392407581260ae47b082c3058a3d7c7ae83650e4a01d42ce929104a2102c769407586ca1c9404982b91ec20b147ae8067024a3d5c1638f6505863d7c1a481f3024e0d9c0ad8099018636b492a840d1ed2169409e82511ec63b4c03a8f5902f624aa206c09305723d841628f5d024a3d5c1638f6505863d7c1a4812706ce17d48c28d5b1ede3dc435185a1174d0d960928f5701260ae47b082c71eca0b0c7af834902b6044470942b98252049c0178cfd19f60ae47ae83651ed235040b2824686cb0ae47ae8cad06ca3b4c1da8f63024a3d5c0938129018600bc18e8765048d0ed612f8f7086cb024c06a801d02fd0ae66648cad09da3dbc24282b8818f32b42d280c708190ae60ad8067024a3d5c04c80c3251e4a24988920709e23da42d2920d0279056e0928f57037e380a049c1251eae245c7b48093037e2bf2049c029004601dc04980eb1eb239241da8f730d963d8423c836501da056c7b282b91eba04947ab80990efa0ed47b982b91ade3d7248bc3b51ee60d94014802300ee024c07582b91eba030c7ac80ed14ae39243ddcd27210a3b4a1dac07702b63d941da8165073d0ed6014802300ee024c07580ed02b63d9415c8f5d00ce04947ab80990252030c01886a10d5e3dbc0df8d8b1ed611f41da43658052024c15c8f5d029b34747b8409382b63d9415c8f5d024a049c06b89170f76024c6648f611ec62f8c1b282e88127245c3dd8f5f024a04a40498f69092a123c24b85371ed649647b94093942e3db415c8f5d122e1eec7af847100ce04947ab80990186024c7b9849909263dbc7b581bf07420532049c1f308e204947ab80c3003a04f42d2872d19ce4b7c0df80931ede0ecc2488f6a942f245c3dd8f5f08e2035c0ad8f6505723d740928f57018600a4244863309163da47b98f6f0b4a06fc673491781ae056c7b282b91eba049409483b7070e3db424584870a6e245c1db8f6d09123dcc2de8f5d076e3db42448f690b4a285a48bc40b1da62fac7b147bb82b63d9470a8f630636245a049c47101ae100c3dd841901263b4a70ac1251eae0264061847105723d7403386d90e2e0444017827d068e3f4c701c4ed1edd347603b825504ae3d846b08ed282b704947ab81bd024e056c38b836d022200bc68e8e031ebd362e29893d882b7056c1c381251eae06f415c8f5d00ce02640948127018600c436c8d8b1ede385423a84f91ed138560ad81251eae06f404c80c305723d7403383870db200a4011807708e2365e58680ea9b1733f467d847709023da466c8d8b23e50e1e011802900ee03b41db80eb091a3db20adc2b91eba008c01480771ee6056c07683b701d63db4244848b090e3da47b78f6b1cea0e1c3e3415b9ee604947ab81bd05723d740338099018636b4947928902b613c47b488c91ce23d9c20c94671b2e3b4a6d6c127024a12142418f6f230a3da268ec27d23f609da15ccd1d057135062d785b70c9d289e7e9834704f91d9667d8cfd056e3dcc241859d01323dc42128a270ec92d760178244857300bc12140c381860ab4017824301860ae47b982c10ff10cae6a081548573030c1568111005e2d7424684970932124c7b68f691ede3dac15c824b060e0e841958f55293235068b7949c865700bc06182ad0572092c67e8cfb024a04a419583271eca47f470a43a18846350476942b996ba125c7b484931ed60ecc24c8f6f091a3db406180cb022200c400e8023005233f467d859d1ee21084201877b247e0ae41a382fb1fa60adc0968f5685732d74305859d09263dac24c8f6f092e3da406182ad022200bc03b827d1ebe0ae47b283a11b5a0c1c716cd251ea92d7606182ad004600a4017807701d638b413e8f5f05723d941228b5d1afd38b601482ad0046030c018801d005e33f467d82fb09aa091415bc5ad289903168fd878306cd030e1568023005200bc03b8f5d05620adc7b08f5f0186365413b40c39eba0afc7b984931ed6125c7b483b309323dbc15b8f5f05623d8415e8f65018a030c1568111005e09dc13e828f068e0d747ad8f5703de3f4c38a86cd007a2eb2713c4931cd538960e2891706363d92252c5a1057e095c11a872d0f221292710c5dd1ebd387623c848308fe) (ReplayFast.packedGroup 6 0x1dc0078f6f00ce01f47b9849901d62c347ac82b91ed2056c7ae8d270052008c03e8f73001e3dbc84d8f610172295c7698d3d1f9102e603e8f7302b63d740078f6f004600a47ac8a5721363b4c1298f6080fb3d6405c8067001e3dbc01180751eae01f47b0818f1eda056c7ae80c305723da42d2802914ae396c6938ed309224ef4738824f1ed61e047ad8799051e38842fd40b980ce003c7b7802300ea3d5c03e8f61031e3db415c8f6902b63d7405c80c31eb2295c3dd407d85723da40ad8f5d001e3dbc033802300523d6452b87951da632747b6406782b63d7415c8f6900ce3d54061817b00fa05fc7b985a504763d9416382cd1ec23d7c6648cbd25223db439692df1cea23247b591471ecd01f6074815b1eba003c7b782b91ed2019c7aa811101760edc6568f6d1ec20e0416482c302aa3dcc7af870b0b4a01f20bfc15b1eba019c7aa80c302220b541678f651ebe0704185871c82f7056c7ae800f1ede01d47ab80671eaa030c088852b1ed602740bd817f1ee60b547b281c1236505fe0bd80751eae003c7b7852b1ed6056c7ae82b91ed2019c7aa80c30b4a08ec73c8f650bba0b347af417b81d2003c7b780671eaa044405d83b7195a3db47b0838105920b0c0aa8f731ebe1c149f9817e82b73d6452b8ed302f616740338f5500ca056c1628f61195a030c1658f5f01360b447b281c1251e4a2415c8d9b1ed105fe03a8f5705723da429587cb1ed505ee0ad82c51ec232b40338f5505a23d940e082cb1ebe026c0bf415b82b60ae47b480671eaa04440178e091da6108c5ae859d080e1dfc8b68243060e46543fc415b801e3dbc01180291eda1e547ac40b9804600a403b80ed076e03ac2458f6c801f00bc05c8f5d001e0b444ed80b91eba003c16880671eaa070c03a8f57018604440ad926501363d7c1ae91ec82b700bc0bd400f81723d74017815b001e32b47b082c502f705ec096c59d0489003e7b2812d05723da408880671eaa056ca4c870d25be49bc05c8f5d038601d47ab812b00ca030c01792651aae003c7af8409059616746df824a825b0ae47b4811100ce3d540ad94990e1a4b7c93780b91eba070c03280c3025a49946ab8b60825b01d47ab812d19fa33ec6568f61058a52e42ce817a82b702e47ae830700ce0ae429c80751eae04b401788cb048d02e67ac81af1ec20ae47b4815b1ee6169420080671eaa070c03a8f57018601dc1c3809b017222847af823b060e3d941ae8396870f06bc7b082b91ed2056c7b985a50802019c7aa807707360e1c0bd830706160e5c7b2440180ce3d5408882c3058e3d7c7b2830b081a52621cdc15b1ee606bc7b080671eaa04441a38401058e3d9418591df07365262200ca571da606bc7b0810905723da40ad8f730b4a019c7aa81c300ea3d5c061802300ee0e1c1db8f6d24a63dac20587c303c205ac6b14387835e3d840338f550386030c088807714a638aa0adc1af1ec2019c7aa81c30186044403b82c9070e056c71583ff82d60946a038f5882b701d47ab8031005e026c04e8f5f02b63daa0d7c1af1759031e2d28cc9018d06be65680671eaa070c15c8f690186094c0cecd3d018d056e249827d034a4f62063cd592956102203ac075018e3dcc011802900ee0b241c381af018e3dcc0338f550376026415c8f6900ca030c2388493091a1c047b58f6d25be0ecc1d0840080eb3d8465680671eaa06ec061809900ca0944380879d02b63d740ce830b1eca0c1c03a80c71ee601dc4d98f6f073e019c7aa81bb0d4214fa128c0671eaa056c7ae819d06163d941838f6100ea031c7b982b91ed201dc2408ad91edd06767b0807505723da4011802900ee1b647b08cad0ec901d60638f7302b63d740338f550376030c08882d5059e3d947af834900ea0672063c15b1eba019c7aa81bb01320ae47b480c30b4a120c12883ff1ec232b4063877d1da60c2c38c8f6487ff094415c8f6902b63d742d280671eaa0b0c6fd8f5e84a30ae47b4815b1eba16940338f550222008c014807704a20ffc07683b702f603ac7b6830b0916121c7b28f6f1ed626342fc43ff80ce3d540ad8f5d0efa0c2c7b282b91ed2120c0dd80c301320194988879904a2169403b83fe8efb0ae43be8f6884a30ae47b4848302b63d742d280671eaa06ec04c80c302220c1c932817b85723da40338f550222008c014807701da0edc0758f6d0916121c7b78d251ed5056e017825102b632b45258f6082b70664128815b005e05ec3b2415b85723da4033802f09063dcc169815b04951df6241876580ce3d5404c81bb0222030c932425183320ae47b48067004600a403b876505a6094436cc47108ea365a128c067057206643b282d3070e3d540dd809900ca030c36c916d04a2201a3b2d45310d616e4324812e8e330b1c1668f611ebe32b41298ce68703019c7aa8023005201dc5ac810d1eca4f4c1858f5c85730ae47b18e451eb10cd61ae8f5e8573019c7aa80c302220ae42388495091e12247b78f6b1eda070c04e83b724c90ae600e82b907023db419a933d1da50cd619a8f6107023db401882b909aa105c0338f55022201dc2748f6f038605548b6871902d63d6472492b28e3332b42ce80671eaa030c67e8cfb28fe3d746a085b502563dcc7ab848524410cd61c08f6d004600a403b8335021a2f5c6f343818fca0edc01882b9082e))) (q (ReplayFast.packedGroup 6 0x3d7c94892490dc6346c7b3843b08ba130a013d0f3004e21d430889cf2505030e00980751eba0ac47048ed304a632b421184751a7a1b1a03ec063160501d606182d30026463c06180131c123b4c03a83b5055a0b4c7b982cb1ebe0b447b2815b083232b47048ed300ee05ec0bf86e3010a05ac03e417f813632b47048ed300c61cd43b987850f4217f40e281bd1eb21a841be8f6f1eae158c1368daf002a1f347b5417b85a63dcc2428dff1edd056e7048ed3195a106404d8063001e17747b58bfd1ece00fc04086e31ec63d641bd8f5503821e842418f6909664e2203ac0c305963d7c1698f73002632b47048ed31ee2097c03a8f5b0e8637042ee87451ed61b9c5fe8d1b1ecd01d600980c31ee23824769825f05963d7c156806f195a003c0fa8075294e3d9c2158d1b0dd6056c3a382e11eb2099c4e28ba50519056e7048ed304be2ff47b3842b13e501d60fa80131c123b4c12f80c305963d7c1698f73055a03a406d806f001e3dac2ee80751a363d9c02e803507723da421289f2818701bc03b80c31eda499c7b5817b02b63da20bdc0c31eda01bc03b848902f5056e0618f6d00de01dc0ad8f6f091605ee44080ea82b7030c7b6806f1ee2004c7048ed300ee2204075848d1ee6167c15a87df017b02f47b140c380de004c16c8e091da601dc7b8888104be10b407580c3035e3da449f8f7305721264249824b1ede3dac183818f1a8e0caca4e800325be1bb403340c39ee2004c24e82d901863da42da861e818716742388e091da610b4009893f1ee6124c7b5892f26f9004e7b080131ee102f671281c31ea902e6161921a80cf108c69740139c123b4c44080130b3a0e1c0338f5d02f63a2c1cd8f5b007a02f47b4859f084a3dcc04084930dc602e47b540bd858a05fa033c013110201dc2d085a31ee63da416482a480273824769806700de3d7412b880500ce02f4009807704a1004e33a807100de3f3403683330b7a3da47048ed30026260205ec067017a01c403785bd01c201dc6cf906b073d02f67048ed300de3d7412b80711ed201b405e8f5500ee3d9415e81c1046e4b1423a816b1eda01f695a8f5880cf22047048ed3001e01dc67e8cfb00ce01f412b825d070e3d747ad8f6327a61f4c0fa831f063a2fb42388315017a354c7b3842b01863da41ff8d1681873d947b98495091e12242078f6f0d6e11a429e407d80ce3dcc4408e0900ee06fc03e8f5d0b7a030c9e180eb1ebe056c163809b25223d9496b84e915de39947b7407d837e019c7b988811c123b4c007807727a610547b4886b084a0e847b6848709163dac7b783b300fa4b7c37683810fa63d6c01e8293010602f40b581688703382476983b300fa4b7c3768425110201dc33a838107fe020a1d0ce091da61094440800f19fa33ec1db82931eb61f4c0fa86751aa63d9c166803f25be1bb469741bf910206fc7ae817b058a3a2c7ad839b052605fc7b4439b9c123b4c00780bd06b31fb47ac42bfa37e0912149ce091da6109401e84711a5106fe0338f73110238247698077057e030c9e180eb1ebe056c94892490dc606fc7b48483046d06fe7048ed31c0a38247698081007e3d9c1dc8431082d030e15f88811c123b4c03b80e908e2030c11b8f690e0e12542478f6d1ede3dac2168a31094a06fc0e281f31eae3d947af835d04ea07bc7ad4237884a1b1a061ce091da6030c05e406791023824769807700ce0b247b680eb076e11c424b849309323da47b58f6f26fa02743c09289240e08dc1c3885d007a3d6c7458f5d1cca4a447b28f5f04ea0a4c1ae83591e050e1e7048ed304ae09747ae8e8b1eb508de03b888100ce3db47048ed309263dac24b8f6926fa4b7c3768781240e4a2404e84991ede11c421683b70592182c11b8f5d0b660e041ff807e87033824769800f19fa33ec001803f007a3d9c7ad87d303ea354c18383251c5908de7048ed300ee399411b92131ec90dde028924686cb0ee41e08f671ed6109ca5442cd88ea106c52742b985b23dcc2498f6b09323dbc1d083b3013a01a41db847103ea07f47ad8f5f055e48cc0c7845a835f3d846568497091e3dcc7b5824503ea07f47ad8f5f04b638fa0c7c1c3038a37320bfccfd19f61394a5c8f6282f701dc1b24153830605a427384f327e9030e7ac83b71eda01dc48d40bd82f63d544408cad1ec20edc7b6807700e6056c3838f69084a02fc05d80bd01863dbc3f0848b00de3d7468e85a31aca358c20140c382f63d544408cad1ec20edc7b6807700e6056c3838f69084a02fc05d81530186101c03785a31eb9054e212877f25be45b437681531dca0c1c0018cfe82f73d641db8f6d00ee05ea0adced3195a3d8416482c505863dcc7ae8f5f0b42095c948872d25be056c7b484251ce1056e7698cad1ec20b147ae825705923dcc2d082c31ebe4a443948777058e3d940ad84f90f8e3dba0adcf59076e3db403b8f5502b605ee0b592b482b732b47b082c51eba0b1c7b2825705923dcc2d080bb0f79030e03b80ed076e3db44408cad1ec22f5c7b9870701d63da4243807d07663daa05cd235293901f62128e1880eb01dc037949f1ebe1bac3a386e30f0a018c44080eb27a60b4c1688f611ee63d94656825f08fe355417183771c71019e0868bd6801f00c415c8f6900ea3d5c0078471090211ec7b78f6b0a564f62007c0230052) (q (ReplayFast.packedGroup 6 0x3b47048ed300c6031c00687a0804f00147ad8e091da600f4005801301da02047ac879f1c910016005801301a23824769800f1eb239240ad86e3031e3d9c002872d240e4b7c013809b013a3d7ca728f6a804f38247698013000e3d547ac8e4901da478c7b784e91ed2108c57f8066800b002c0098e091da6009c7ac8e4902b61b8c0c78f6700ba00143c581091ec2000407682350466167406380bd1ee23da413c8365086247cc7b940059c123b4c0c78f6700260344067800f03da001401a806707723da20adc0011c123b4c0038f55004e002c00980ed00c6003c924800d0f42031c0dd81b5029b3d5c07cce5f1ebd003604d8099001a3d7c7ab85690465009e03a8f61001600040038f55002603547048ed300ee004401381bb03863d5c7b78f591c92024c371924901823da464e8f731b3e1abc183839d036a0cd2060c0070e2a3d52049c013000e3d547ac8e4903863dbc0768e091da6021469381fe804f01d47b080071eaa38249548ed28023001c7aa801301da3824769809b013203047af8f570ad235e2005c01301ae0354067814c8003004c0c280011c123b4c005825904a6024c7ad81f51eb9002e00980ed1c123b4c03180071eaa3d940e0800b251e4b5c93780271eba0c2c07c80112329009e0008e091da6009c01e8f5b029307d4009813d81aa090a013c001000e3d547b281c11c123b4c031801301da002c3d086e301aa3d647248fe3027a3d6a005c0011eca001c7aa801301aa0344007809b013a00347af8f6b00163d6c0fb94a71ece024c01386e3249203e47f18f5c81f30c2c1194093802603547048ed304a6090c7ae402780263824769818f1619002e00080071eaa3d947048ed304b2002c7ae830b0fed002e57d80019eca004c0138f5d012603e47b38b0d001e026c7af81fd013a3dac00980d1294e3d6c0058001060e001c7aa80751ec204f43718703232904f67048ed304b2004c076879f010103e6009818500262c347048ed3085203e4376879126b903e6704813c8127001c7aa81c1002603b47048ed300c61e84371814900ea03e40498f6082932c3400940f9800e3d540e08e091da6004c07680d1019e003c67e8cfb00ea3d847b18315063e030c7ad803d04b21e7c18440c383ea354a03acdbd0025009e00980071eaa08b47b280ed001e01dc33b87c5066e3d5c17a81a6800f004c6de85ff000e1b8c03a8f5d1a7a13b40138f6e800f003c03b8007123e05a2003cf6100ea3d741838e03056238247698253002612047ac8e491a4e019c3928007199a1cb205ec01301da067203ac00f06b1009e240923500263824769840708462c32009c0271ed203e40098495017a3dba009c17b1eca03e40a480271ed201c47048ed3002601d47ae825300ee030c7aa81bb03863d5c7b780a10e42056c7b9417b81f2009c0bf8f6881f305ec7b68149004e3da4038801300ea3d741588e091da6094c656800f00ee06f47af80f91ece00fc214818f061228f4371809d001a16749248f6b1bd208cc24783071c6a3d941858f550a1a05a207cc1bd1ebe028c0bd8f6d0292009c7b48071002601d47ae82b11c123b4c656806300ee0ee40d7928f013a3dac2478e3501d63d941678f7301f201d47ae8d6f112506be0de8f5f014605ec7b680271ed201c40098077035e06fc20b8e3501d63d9416780f8837f004c03a8f5d056232b47048ed300c605240138f69091e3dac04e8253254209fc07481bd1ebe33f467d84e509de53420dec17b1eda05240138f69002601d47ae82b11c123b4c1298cad00c601dc04d81f319ce3a0c947859d0e761e64373818f1ece0ee40d78de923e6105c7b58f7301d217747ea826d0bfa0dc45508f64835f3824769801300ea3d74129817b1eda1b9c0c78f67004e10c47b4418f807e10a4697417b8292009c7b48071002601d47ae82b11c123b4c1298cad00c601dc244817b1ee2220407582cf1ebe026c0c7928f19ce1b9c2ce8d1b229a3d9a0c7c17b004e3da4038848900ee220407582d5031d05ee7b8817b1ed602747b980271ed212240a4801300ea3d741588e091da6094c656806300ee168421b8f65031e1bfc6aa821906ea1d04171418f9eca05fe0e081c5161505ee0138f691a56167403a80271ed2004c7b9817b1eca05247ae82b1195a08ec703417b804e3da424481491c123b4c00980751eba094c03b815b886e3dc20a4c0271ed201c403b8aef1ee605247b7847708fa3db47b5843524ce18146f44149804e07fa061c5ff004f030c0648026818f0c1c007807702d6052468640c39c123b4c0098cad00ea3d7415882531a7a08dc7b84027804e01b4063847b09023dac0618f6e818f004c03a8f5d056238247698253195a0672061c0c31eda122c7048ed300ee499c0638419083e35745a784c2818f004c03a8f5d056238247698253195a42147b98f71059e168c7af92910e5a492496f86e3080a001c6db402781863db400980751eba0ac47048ed304a632b47aa8f63004e16740638f731ee22204212823709023dbc7ac856302b63d9495b872082b7094c1858be90e5249248b686e3232a000c6db40c7802601d47ae82b1195a031a013c01300ea3d741588cad004e3dcc063c483018d009e0618f6d002601d47ae82b11c123b4c12982d900ee3dc424685a3084a224c3ef87dd1ed63dbc7ac8563004e) (ReplayFast.packedGroup 6 0xe5429784931a0e0f248bd81a71b8600bc72385ab2a021602330c66106f21f8c33f85390fa236643ae948a8f7704d449247a79a820cca3d0c50306891e7e0f29072800f0794003479d83a208c2003c399000e41ca3ccc34506c91e568ee86f684d70abc135478b86e21f8a3c2c4d10aa23cf433786b526b6074478a47818ee645123beca9d154e46e4573477389da341c6cc46d78ee62baa332c6650dad1dde6588be51b422d2a3b9c30b15511d9632086390c8e1934779474b8ab2392a3a3c64b0c82191c3268e89288d1d1609b813900691d0e0f381968e8336448cf473d8792389a39dc4211e951cd632a93688e5b09647934725839a323238ec47926b917fe2ff87588e33094c733471588f64a1a11cc475047104b6339812c8e1b041439e470b8392246a115d23d04551c1e2f594708dff03bca5b46d980725312363c673202d1ade037949e8bbb17ac2ee46b18cde537a32bc10129d518fe035947a8c5307dca2246138bda50fa307c4991085182e301947c8bff489c9ab45fd8d1245422a4c6770a9117ee35d92248bf30bdc44745dd8d7e4eb22cfc5d1144915a607381e68ac701648d8453f858a396a29ec057077611841fa44bd8a56459a258c2cf1ae9129631f8fc689470f8423342d185a20922200c40115c5120e33485511e7a4d34773914488b70914745857b0b2910de2f494d4881b155465f40038532000a205ce9306bd10267ed87a715e1081e11f8206880f09c48ba41df8ca649aa0eec405096a17ac36181dd03be22dc3588d5b0c4218c433882c7072e101425a85eb0d862a14146947108d6015c8e3418f8caa063a202c6c32769100e1f4871a880313f456643ff986e2a5a114c05d04510ede17a812b19d105a64078168876b15fc13e43a185560a841b494c287370f849384387a9ae189213cc4df04f10e062b388a284db016c78b421b84da086c7bc437d84920b441af437b89be04fa1b2c33106660b4415f435983a20e7a19ad1bf27d10c7e10a87a5236a53c42c4430b9b560c263ed82e38ee25022170c5391b320664a4842cd9e3a0cf2127c427049d0b2e030934b23a621f215ec6130c1d0ae632582f905ee44a493842b58ca636eca1042a587c25322149c5c50cb64aaa068c49101a109e602d933907ed09b6053821b1fea0a1c806425181aa3342127c58517ed092e017803322621da41fb423b80b62d9211bc95d026a2b2a118ca510d6908b61b78379177908660cc85390a6e24220ffc2d7281a0d7a0fed4d3105d07b602980b4837f27dc2e98c26837b19bc40f41bb96d62c5c5d9948d156506be02791dc833b17ac0c7c6c30d3d06160c290d52166093c7a941859e023ca412e909c82ff3bfc82f8f13049e419a0bdc36f1b1905760ae82f5260905361f584e0818f04d496c4027818e284c0638ad3018e009c44e865b18fe21c4a18947718f9031e01380c7114d009e06386590c52189c642802719162b7450d85d304263b04180412d8afa104c2dc4027825a196432e8b410cb6323c2bb8a1b0ca622bc45686570a1225b42dc84150822305c2eb807b0d8645ac2f4871b004e056c7a0412d8cb2196c6478577273d031e32c80c7190a196456e85f50cb6323c3018c91029a45ac38d805d041215dc32988af0cba2d0445686290cae189c50d812d0a0a305c2eb83010e9e1ebc0ad9203202e4fb40bd8035043a29fc2f0826717261a2c1e8417b82ca4fdc97c91d70da5056e18a823f17da532c0bd412d8cb2286c09685d70a0a305a096c6590cb6323c648814d22d61c6c02e85770ca622bc32e8b41115a195c73e812d047e16d40ad817ba7ee354a0adc64d05ea0be419185491726530c0d390f521b20d2482b412d8cb222bc32d8c8f0cba2d0445686572406405c9f6812c829b196456e8c8b0cb2286c31485d30293084c931412d8cb219745a0865701f313c419940c78c02031a068c3bb27b1031e32d8c7f0cb613f462c40c380623b52060c0a500de0b4c44b40bd896211ba049c06f018501de265865909c20f346d440758be21662033c36d2561009e8e683a30c49004e34a801188ce2134236400f8c9618f4197400d80aa471a005c16b027e1bda003c4a30a3e0dd41bc8920800b117c6ec80212721000e2f9846e80033d64000801302123d841598f65055e3d7c15a8f7305623d740658e091da6000c6d286e28007004c0848f6100063da400082b31eca0ac47ae8d3b1afd000e00082b31eca0abc7af82b51ee60ac47ae8ceb09790006009800100063da47ac8e4908ee1f92001c01308ea2c32000c001000a3d740018ceb1c123b4c8f08e0c800700147ae8001000605ac7b183190675000e7ac800301261bac3a386e3246a001c7aa81bb1eae00040028f5d00ea3d84007800b06460ca40608f69001a3d6c07c801301da3702006c0131c92035406880cf001e33f467d81f501863d9c09682cc8017004c00180930dc61cd40038f5503763d5c00080051eba01d47b080d5001e01dc72f8f5f1afe07c43a54003800200147ae800b000e3d5400980ed1c123b4c0319257000600f49348f5b060e0522005c00f013602640a640059c123b4c03b80051eb607bc00980ed01aa000400580270dc649241198307001a1cd403a8f610e963d7c11a80071eaa004470b823103763d5a006c0051eb607bc00580270dc6492411980010026)))) (q (q (ReplayFast.packedGroup 6 0x31c3a6805f1906031c02f87bb8a0231523d7c36f188a36023c2c69d22f11d4632e92be8e9719bc1dc874b082d1d3602f87510f0a1d340138ec68f4f010c939925e8f3b30ac5b84785818e017c569477d83961b7a3a3c747156e175c4d24751818e017c3a88ad28eef50c44ec476d8cb6173433d466186e219823a8c05f018e1d442818c54835703cc0d54751818e017c09a89648e9f04d4494474d86d2017c0638b8a8e8f17349ef43a18cae0e82118c1cb04611b5e1208605273d0e761ce82c726e119861d389110cf90ede1db85928a8f192c972447388e6174c2eb8bb488e7204c4ef43b79b4e087c2cd4349836e4a1219fc6790679031e28480c68543036c9f682a0861f462c67b42a18cee492c0c341eb81de22a20d9c135126506ae23981aa818f06cc063850709fa017c1b482a103d62b3a150c957026a41245be41b3818e13f4282850700be1a5c0d982a106da322462f42a192ae04d462e83a70eda1dbc8da93131b4506ce5688aaf159e19bc2a386b506da46042e5906b1595031e02f84fd1789017e1b4879d00be031c0d984fd09262f3c4998aa516ae2f3409a94948367142402f40c780be14241b484fd1dbe066424981b3018e0a8448389630f861eea150c1350541031e0d9805f0a1214141b48edf1a0e124c27e8edf0332031c48389630f862492063c4fd018e0a8656881eb86162a6a063c69709fa1504268869d018e36ac185931519ea1f6c57a82eb0ee219dc6e183a7228a0db43c240c799da11145c48ec7018e4c1c31382d90e9e31e43d7895a83671e741b4805f09fa14242828edf1a0e150424984d118f606cc33b8dc3228a0d140f5429d92c204d456741eb827e341c14e8f15076e034c04886f712c106ce09f8399067e2c444b08fcb1a0e4094839816d19d234cc79b405f86920da43ce805f0cee07ac150830f036619845ad430f86920da43ce805f0cee07ac150867315c22a74549830f134106ce0d98af914ce140c49441b3a09206cca48434986d21e7402f867703d60a843398493173a2f7c6508b4906de13fc61085cb1b190a862498ca715ca2f745a38a670fc907ae1b48b7f00be19dc3ce8369092619cc6348c6718c62cc41878a0680bf0da40f5805f092631a202fc1eb09a2017c298882f0f3a0da424982a10a0613a427f8ae703ca11145ce8bdf12e23084177813528da4c1c313874f0ea21d4c8da87af0dba1f6c3b68ca50bca05bc34083a70692109482642a18926329a0f5c79d03d62f74150879d06d22e6c2818ae512de04d482442a18f3a319a0f5c4d100be14c429c88710aa6153ca3187470d89017e1b4819900be14e477d82a10dae07aa3a3c5f50f891b5e32c836909261d1c36b8b5b178e0bbc281946d126d1d1e1b484930efa35a43f446d78cb2134436b8b7f16ea13fc270929716d60f343fb85d11b522e6236bd1b90fce50b20f5c2a106d2017c2958efb0926313c2688ae718d2140c27f84e1252e13a40f2897118420f3464d813503d6174493c8fb51cf23eda150c3690f3a124c653836903321e7415042e186da0cc2150cb9b17ba5244572405f8f3a017c27f8c6709a20da468384fb00be143421c84ff03ca1e7424982a1068a0ad6005896285432dfc0ddc30b178d017e1b48d07228a06ec26884fb09261a6c34886970d3a1d3426883691a0e13ec2979389092606ec1e080710f3a518c34e8f15076e4fb40e880b100be11bc6d883eb0bea31a43ee92b118cd017e3ce84d109f601c429783c12712518c32582b527da1a6c8a283690e8e124c34b869d08ba017c2fa85bb0c3a0c5414b907f20fa41cc83a905b0d4616146138cb10bae28aa02fc0b10f3a0b8415085250dae06540c6831500be0a5c83046d7865a16d484042a181621e742688503029a30dc8a78345054218548548f4304ba442a170c79d140e140c61b834505421854840429d8d361a443d341bb89a214bc1b48d0709f64e241b4849309a214bc68384fb091e1a5c34e81bb082210d498d41bb86d2341c8a2849309a20a740d0852f09f60f0403881990f3a518c34e87df0dae06ec3fb8ba119621ddc1708be48fef2e545ec87c3193506ee24987f703762e745ef8b49291a468c89941bba78a36ac32c87d11d921d7409881bb0ba21fe45bf807717311fe63e186618cc22c223fbcbdd194e52445cd47ed98ce1f96281896e8daf1a7426894630a5e0da468384fb00e20f0414e81a1228a1f7c1b4829d01ca124c3ce86d706d2124c1cc8d0703321e74268869b0d220cf48f28ae70fca36ac3e88a93153a2a9c3ae836f05e51f9654c8ab91352175429347df8ed215dc0db94a70b250a76268852f06d2341c27d848f00e2518c34d86911e2a069c32787e5053a1f7a36bc6d7153d1f96247807109a2518c8bd87c4853b104421a829d23311f7e8a28cd90f8b1a5c34e87c489271a5c2a88f3d0cde124a3cec3690d2e19a43ef85511e7a124e35a84930f391f7e1b485010a1e141c5bf8ac727a22f1c8248c688fbb2f1c1b88b7e8fab143c9bd47d39f76521c7f947cd8c960d923e5cf15233a069a0a4c2ef02910a7634d86910d2e1a741f082a5053a11ba3a6c78519b21d3430e47c7a3ea519c670846e8f8b365430e47c39ada50b23decc99143a44d460c47858d361a446a083368daf1b5c57444938cee134434d86970aa20c0c79e86b50f0a) (q (ReplayFast.packedGroup 6 0x1d121dbc019076d0a8600c82a08fd300643f4434980320d220eec01903b90e1e00c83868573006415c424b8032092a0adc01902b522de00c8ef4916b00649b648b18032354a44dc019294d061e00c818690fb0064a7c487980324f3a43bc0191c1521d600c8da690e70064a8e486980324bd2432c01928ed1c3e00c870e8d73006435c4863803243ca42ac019209d20fe00c92529067006445b48318032426a40ec0192831205e00c9420894f0064253481180324fb217dc01905f51da600c87689013006477b47ff803244a23fdc01922811fe600c93c28fe7006472d47ed803238d23f0c0191cb91ef600c8d948f0300646a6472180321c823b7c01916b11d7e00c87e08ea300648ae40eb803203aa255c019095500d600c8034899f0064267473b803244da396c5ed0bfd169e2d3855120d61c3633787808b5304d493d45a780322fcc2f58b6710da300ca3a8c05155e0bbc4f582130b92498c60345a58bfe306a144ceb305121eaa293c5d30b8a27c2291c4b9015a11aa165c54301c105fe2a18e2281c319bc6cc941d2289037e2a8934c80e31b0c44d406b847e4e0a030c10d27a5009609892be804717ac40f401980c2009400c80df00e2501c03580231d5a0d1428092168047009400c80231c7a01be280834480d701bc035817e80e30184037806b20c2009445a406d8a824512030c0610ffe01b4285880880db006433c8345004b143400c8071067201849a587ff103a0384030821310e6083c40885f104120094037806d00d61cb485d92cd0c9618f443a83370b9a196c54440e1803201c440e8339269601843ff80e110ea17343b6865b0fa21f5c8da87ad06024c0c31582eb107e3f4443e85230b4e0b2c2d445238bee21da165c0611fa221d403785a505960db489f40e180c219d4904943110e501c603080e100e2143c43c44a585da1d4219fc5f3055502ee05d807e81c30064291833c80e30cfc00cc01900e203843f940718a1a01c200cc16b00e2008c00c80e10282141493640e189fe01c6070934b004a018403884a5106501c6037806d065a52141b6806100e201bc1d3876f2626512433f865b10e9129640e91330fb61dc49b983a904120b6425240e19df20382252c06f00d63cba070c50b01c2037c3bc839f004a1de4038806f00c220cc43e83750d7e149c342866720a621d2012c4a510c61c3400c80252526089a386c70d00de01aca9087fa894b167439d867927821c34252807100de1fe2252c06d0e1a01bc252836d065a20c43af873a894b17d4386807100de01b43de8831065a12943f688170d5e370a40bc73b23a621a23f6c59d276e1cea3dec73b0e1a01bc3afcf950ff5149e037806d0a4d1cee43286bf0e1a524c342470d875e21522e3c5c70e1a32a42ea8c288e1b173c2e48c248b8f27d451485c71459165e2cb8f51223244822dbc64b0c82191c32685bf25d621aa2cbc8c10e763d3a26ec6530d16312c97a434f8caa4f2c26e856283b715ec0fa859482bf0e540bc415d832206540ed8107011a007400f804b082a16bc2da815f0a1213a426185eb02ba1c3440b861d0d260f44236828d05fd057620a819503b6041c28484c30bd6140c046801b0096143c2da813d02be165c035824101d6057445882ab0b6e0d3c63345b798ce31843af8a0682bb16dc0ae8241003e16d4458861305d11d7e10985d3214d0d3e56f87f523f226820edc4e90b6e16d430f870d00d6041420a82c5011a006c075815d02c208fc025813d1242143c0b585af02be165c2818509032224ac0ed819905d236c42f682a904ca11bc5608b7f069e1d7c98987bd0fda281c2e9907e92570b1419183d112d20ba23fac7f5167d248634c86930c352326050922c902f205ca0a42898e7e0a22458c69d00be21c2457d3eb0c3d057e028843302be06548ee415f89e210cc1dc815f0e1a5004457843300a204f41dc85030b2122be21994668b230fdc1f985ef2599057e0288433011a0ee4219867700a2537403580cf01ae4fb420b8331047e16bc490413d80d6013c0fa815f1162023409e81af019e035406b8e7f0cea16442d788c907724fb401a815902b6244491d81868b2301ac02781f502be22c409e808d019e035473f88af0b5a1d6c0839377044e232449786750b2208840258937198a0bd4495493780d6013c0fa815f116204f404680cf01aa39fc45785ad0eb6041c9bb822711920f6c850492f87ba483a495c0cd17dd22be02788b1011a035473f81f5115e04f2490d23b1221247e1b4835e923717b44f14917899e1382488d29d21412426484903108fa40d2484c48108f640f2458c43f03ea110446481f51161232e344864f09af136426b80349193013c1138577296502f62f980bc9163292c9f4861e915f07d47828226915b3cb467b85989153015411348a389821882450c18d06f522762188de8912f4bec79b488f83520d9a438c69719e121760d284d9025d210e0519064904703d412f92451a35207e32a869e902744cc89e932e901f0a346ce480583863fca09ec13d01191ec63d889ab0422084c52247f9a216528c86447f79f7e00023f4c39905f637b23f3c09b012e3e4a3f2c6c3096a189423580ff0f890ede2f883b7036e44a23efc6410c9616ea3e2c46b1162119a3e1c2132502172441140cd8d2e1a748b582970c49031e17c80cc80bf) (ReplayFast.packedGroup 6 0x167c24989ee8c4717ac30e45af89da0cda0fec4cb03f9153e30184150b7110be6838532881f178c4cf42b58caa1a24265864e82bb0ad427f815c865702241154323895a12fc07542b582ba143415a42cba85e0b8215ac15d0cea220419582cb064603a406b84ad0c06103c4bb8db10c3e16e44358edd0bfe13b42a780e901ae45cc07385390cf20d14a27836d28961f8c2179247056910be33c8345085e45d4311813f02ad10be00e81a8864710bc165832b02ba10442d7832310d61d6429c85f50d8a31a22d7c15d082210bc165832b0cea16bc44585b909da18042fa82410a7219d433c8881068a0cc47c784d10e4e1b14365488b8596220421782410b5e16b430f815d09da14e419586750cf20d14198836d0fc61b2ca868c328d9707646b087f3056916be0ae842f04820b2c33a8679110212fc075816703b25302217c42f0595148e1c980ea885f19d40ae867908223f342769396865f1a74a17432587120e2c07542cb8656057433a888108224ba421782cb01d2035c25681770c0625dc24d861f0afa27c445b93bd1dba1dcc22c83e301623622165c15d082219d419782cb0c9a0c9427d42cb865e0574195842f0a4619e41a28241082241ac20c8675060e16bc36586370c8a1344273930f1b7e488c16547df80be0aa2165c13f20fa41dc7f5907905963eca365c2410cea22049e684fb0e4e1b2c6b0814f1b920ada393d377056e18d634c86930c4916be2598c328a470cbc11f824102ba0cac20892e9110204b473080350c924f3407584bf010e110c1f18c32865f0574195841125d241ac7e6832e885f104429184ad0c0610ba291c2f50d161044974906b0cea19e44408345065e090411f85230b5a16bc193838b09f603ac31b84d1097e2304043844300ae4f540f281a902ad16be12082f50d1619d44408dbf02ce139c07582b7097e1a64349869b0c4a01344c445238482104433a88811cc219244f893cd064e03ac25f8db10c3e1ef44c4432f8cf20d1433a88810b7a512419783330bea181445b836d196e4ac404384bf088601749f18a22865714140ae430b93ce174c5f342e1854622a4153415d82ba132432a86750cf20b842fa86010c0606fc36292b10a720db42818345061616d427d8325056e50540a7802123b90c2e0ae82e10bea18040df86790a060d14958836d0cea285a170c15d0cf213f4281832b1b561f6c3b8815d09fa0b8443584e90cf20d1423981e515060e9a170c679068a19d418585390fc613b4170430b82ba04b427e89cf0d42132433a830b09f60c9c0f28a868617195420a85af07a220a4a0a814f23aa02420aec15d0a720c2c2fa86010d8a06fa185c9810cf20c2c195c1bf0656175c2e88a1c8617057418584e910d50c2e239815d0a721f8c1b6878b0cb21a8433a87df0e4e05841858241025a2604440833109d2063473086430c6a2dfc2d28523116a21742ae848b2732187a291c0c50b4a0074291854f0351148e44085a5018a03ac25e8c330bd6148a3efc64909ea16e2393c9810cf21492185d45f02bb41ac0df815d061617d417a8726837f1f7c0df472788e64ac41b88726861705744c08679061616d46e384d118a91f7e2eb89b2861705742fa906b130219d433c93a1066e0db4958896c82bb41ac4c086750cf204b429281610fbe27c42dc84e5082a057444589f31a820bd44b6847306162dfa4f9d4151243482c0a7488b9242220434c86930c3a064c03047dfa0d625b44c086790a4a058423986751b561f6c3b887df111526ce2e88a2a930327cc2fa937f130214e4362896c9303142433c834513e617d433a8a250b6a26cc27d945d00ce26024d9c9f30c0a180c361888102ce03ac4d981bb02121012512c5f50cea2604958836d142f0cb419784f11f9926069bf898093e7276c4d949f18c9216bc27d49db8d8617ac9c349b3936627e24e7c6750b7a1f7c07c49b38ba6175c5fb49a582ca04ea4c6c9390ba224c2393c7270ba22d9a4c0c4fd12d925de301840f0b7925c655d85d115d525b660585d118e125a64bb85d1129d0ffe26583fe8f3b076407543ff8caa1a241ff437989a622d2179c209235108b60cc8c1f03322eec0ee8c2f163e2ae4533894d0a2a30220ddc5eb277d06660ee822d03320de40dd8dab12d21f3c3ed82f30ee250245d841bb83ba1e720ccc1dd045a0de40cc879d037625a20ccc37903ba08b43ce8dab0fa21d744b491eb2692066476f8bb092d34d245aa4965a6922ed23ced27517790de60ee8b2115e60c2c58242f386f244ec95c91af0a720bcc0cc8efc845b1e74582879d045a2d523cec79d06de30ac5904957854e45a4454486d9d1209ea2d2c2f503ae074c062833683bb0774280832a89271734611432b8656307c249832b0d76077432a895717ea2a1460c85eb10da17142d2449386561aec0ee868717ea30342f58493103d25762a1880e92b719bc6be49579d5221ba386c5510e1924fe06a9152926f035c07381e0925f3df47fc8285201d24aea0d86df238921b6559946b14bd169e0ea84fa865713f40ee42cb8386044c19541dd9802169c4368bf117fe1aec2a1906b271a0774165491789a253821a7c5f51fb1006600c834e9223006448b48438032210a464c0191191232e00c88ca89af006426b48c18032244226ec01909b9158e00c85628a7f006429f47458032))) (q (ReplayFast.packedGroup 6 0x1d0e2a88d0a8acb2054a64454989ae14ba1ced0830a7247ba1a4c5f1069108ae2c788c080cf091416282a28007000c282806682b328442e68c8e80cf000c27e8066812727a42e68bf880cf057400186c30bd21e840db80cd01260e74312861b00ce087c14b8159231620748e081de82b31e840ae85e900061b0c1ce8067043e186c33c80cd012606dc26d88810b2605649e4887480cf000c361815d0bd20e7430d87a10c4a0b9c0668093045606dc2cd8595231634fc8bd931b01ce17d43a68ced0c2606a40338f08873b000c3d0815d019a024c2f486c3098212bc1ce861d07424ecc16b874d054d05662f488810b2618f443a940d278e1d140ac8344874306dc1d0859a873b000c25784c10f42057406680930bd21b0c0db84db0ca60e740b98297284e02242b2439d800612bc44087a10f7a057406680930bd20ef42cd914d0a91024e0ae85e9077a1b0c2bb8093073a1d0c6f0439d82ba1c6c1dc8f050c0622042a487bc819b1b0c2f4865313b606ec25a80cd149212d423591c105360672066c4b513b6194c38d916b0c0603341ed819d073a50523d0c0030d8605742f487e30c361e844c786248fc7057400185e9096a1f9489887e3004208845dc4871865601e23f1c15d00061e8425a87e28fcb12d40ae87a10bd2164c2bc87e3a72233b45f885cb18b11e868b591d122d617a436187430c4a486438d805d0cee15dc2a786531102024c40b8d390fc91d0e2bb86d70cee153c2f48881096a13041de809301d6104c2a4463f83b215722c5c2770586456a187cca10b9a288a001c00309fe0c3a2b4c8810572194c3cc44db848a4fa42c5430f8cf20574001830f1865130e059921928650c3e286839b0c7a190c32482a518e6220415c86530f320e6c2bc863d0c861924329816509e218fc92640938bd249c45bb8594800719e400187a10006024c187876b02ba17a446f814f03ca514432988810cee1324261816511d6158c8b48035186e015498e8156898717a4a28888108a6136c37b801924e10c3e28180038cf2130c1a284c30126000c187822a88174a0c146430f82ba17a41de86530cf2060c33b88710816190c32585790af615a46e385390fc60db43a2913f0d2e52e47498e8b061e0354362d3b3054d102e33c815d0bd20ef4938913100ba0fcc11083b90e9a371c29c87e30d8a0db42fa840b0c521d0c15386578cae187a3a1c65905b208fc6a1874290e319e433b815d0bd20ef432985950c86192c2bc85691b8e14e43f186c506da17d489f94b901aa0b1445744c38cf2130c2924743a876275a261c67902ba024c00185e9077a17a4329888102c2130c22982f705f20bd49388595115a017443883b91b8e252c9ee91d503b205cc3a1494b848a04f449f81969243204477747458bd2192c3a244538c96114a475c8810b3616541f7887489b7194c2cd859509b6190c325863d06c9237e0d794670b351dae3b585cd0bae252a3b5c8df0b9623aa3a2c57b066e4fa4745861c88a718f40ad424b87b649c2001c003012619e40ae85e90ca6220429283e909924a5c33b94c90b2601643b5864310ea05943cc415b8666056c19841db910251441f492970b2615ec3a240038a0622040ae800307b60fb4408809302c219dc2f486530456092c2c784c3031a36ac3ed877110e2076ca09836d2562114c1d38bb690e3204401a88c109aa43e409744c3a822076c8de424b812608ac440815d00060f6c1f688110cf2058433b85e90ca616543b4824b0c92190ca08818d098615a46e385390fc61b141b685f5066e187c42ec2c5297115a66d587db0ee205743299401082e0b6407494b928260db49588453074a2eda229c5d70b960e9c4f041fb897212a4075400382ba17a42c9888108a621d42bc864b0c9253240fd809302c219e4a088221031a04bc26180031b8e36bc233400380065002261c12f012608ac33c84a91982371c29c81d30fc6157442e87dc88a705742f485930af2192c32494c903f6024c0b0867700aa087c115830f28260db43f185391b8637a46608468861f05742f48679281e3a2c74993e9280221c46e3835f0a721f743f1423f8bae172c50f422ba846270a0adc1db281d04b606b8568812719e40ae871b22d601742bb86750bd2194c440854f012604b42929451099220a440b845310f21a34a6591d527de130c04592290112186c0ec93cd047e4972096c50302c219e40ae80930cea15dc2a7871b22d601742f48653110244c41f983bd0d8e04b4209938b0c52090409e815b1b8e0c3c11081970e9a07343c08831054d024e38d83e90a4a220438d916b00ba0f6c40886530aee19d42a789cf0456024c1cec5e90d161a349ed839d1bc211ac14c934684572204329871b22d615dc33a854f00ba0f6c40889cf08ba473423180930456248404440938aee19d4329888127c20f440499202939f058433a8db502b60cda2a6c671072a153435a498993b617ac4c487e493671b0c4ed85eb096a29243f249898bea45da4c0c5f5268925b68cc93e09153122c30d440b85ea102a445c8811115102e205913e82bb05744548505092522a60ae8527a682149a445c5ed0f7a1892365cbe10b9a277a112c033004208922cfc59f0d95149e2938a1c90d7132427d47279dfa12440fe46cb94561734655459f8b8a174c51745278b9a3252249c59f0a4e) (q (ReplayFast.packedGroup 6 0x16c6c4415d83fa115407381450e4d0566344883d0fc9033603c917f01a213ea05cc2311e7102de0dd91bb232d02ae34a86970545021e2fb881280e30a6405b4019882206dc2bb91cb0375002e1f28974800f001c27f8018800f000c0388019000e12fc17380d701aa034c44586bb0c3e183400581b7048606ea005c0710032001c25f82e70c3e17d406b80d311161aec00581db25620572005c00b000e035c06a8071003212fc069888b0d760b9c30f860d00060e7c57b86351236220433984110b6e0d7ca5782710d8e1cec43e94a52871002e0038071003212fc173891b0156021c087850d03c9001e001800701d205dc03885ed003217ec18780e7095a0e7c18582a507c20e6c066864b025a02e448f8341047e113c0058158868312b459384a2817302e414a8b2708d10c2e0038071003217b42fd817700060c2a0bbc003000e03a400c8977048615fc0bb430f8f320062005c67900060cf4005907285bb068c0cf85330c9a3cca0cfc1a30a69058e3de828f05b9002e001853b0b9a26b2003c0710bda0064440874d000e17fc28284470a4d001e038874d0bda006400188810b3e0edc00e85c5061e0e4409f800705fa002c6f681a518a9002e17e84d502c6067c0974007800619e41a081e511020edc00e9247027e001c0058d0709e2493405a8156800f000c003453b8a761bd22e2c1b7037631cca5787971bf9167e038801900060e4418580030e9a10442e585050b3e17142e9c6390b6d17163398f3305ba09c439d84fb03aa50741b0459f83ca000c33c834103b60e64839430b9c360c2c2cf430f89761b0c98d430b861e000c33f87cf22761d542e985cd0b8a0c2c4dd45d398d6174c50545cb8bda22043de80eb0c0a39842de857f295e0b82038c01909fe01c22b2c179035101c600c850500e1066621884fa80e300640cc80710d7606fc619454fa5de49c21c8c50d003106fe2f484b329fd05e61c8817881271ffc9384071803206fc049854f0d8612ec6f085e9131e01c22a7c093003214440df8093136619e48be4093803213fc049430f8d9617142e989e086170dd499785f70b42444c2004093837e0c3c61981bf003212cc185809289870694996430b8fc60a9402a84c2847f0a941f0921908d1024e5e3809322661f6c3b8881323e24e020edc0030cca08fc2e9830b03b60dbc4e0423f800626b42e9866482bb000c18581db269e05720edc9d50ba62e8a0dfc01925ce06620ddc6731da1066600c81990376174c5368511150106ee4c385111315066600c81990ba606ec89987d1236a2f6c564851115bd06ee00180930a222d0a0ccc019033206ec5048511143906ee00c9375133a14444d041998032000c0498511137105764e085d31699024e00193431665006600c8747037606fc00c823f0332024c2f681db0ed6057432e948e847f08fc0dd8019012508fe2b2823f0cb6153a2b2c23f0b8a06ec00c8bf703ba26cc60c423f837600645fc8003003206ec11f8b1b0cba153a11fca6116364dd461141bb8b96175c0df8019047e06640dd8a00847f006411f41bb8d8617a425a83e9037611bc90c89748a9f06fc1f49297026215920dfc0192259066600c849282bb000c4d885cd163500660ae8019037e000c0cc8577080642ec1048b1326e62ab2267c0fd054d06660ae8019037e000c0cc85ed0d160da40c7854e82bb00640df815d080613f45fa415d8032000c32b81dd0e8a0574267474583ba2c6458e8b210ae236ac58987d10f66262232bc0190a9f30642e989ec899f259461344738be6207a00cc1bf09fa20542f681bf11021e842bb81b728a2496c00c93fd0e89006640a87a10cf2000c19e8473036e06fc2bb925b110217b4a288035099e175c00c451f8532195a00cc39928a245ac38d85770caa2204339854f2996006432781270a06237c0f290730dee26b428f44279f5e3ba47a384271e9922b69fc8f3f084a43f240ac7a1037e000c38d83ef0bd251442bb916b1102219433984c90a9e13746b8839900f24b5439a47a1837e13f400185d1115a2d0c40a87a10cba523c4c6934912d122b62e888810bfe17ac62348158a0606fa3d0caa9269225c2353c6590d4d06fe0df888110ca45ac1048003115a20546d585d70fa246d43d048ad95a24dcc59d4815933a4dcc4da47458d1645ac38d805d0aee194c33987448fcb134445a47a1962a45845574745877e21a2362c6c5054515a636181ba82bb174c2e8815c88e7220439641bf837e22042ff937f0bd630ca0dfc1bf0ad211cc9a480031376175c58c45698ba235ea0aec99b02ba27bc9ba898482bb000c4d885d11375056e1c6888e80cf3a4c03340038e8a13fc3d08745000619c4343815d0cf222042f486bb02be1ac41c982b901d60c8c21b81050ad20f9c40a815b0fca0d1240ac6531102059443a84e726b51f9628687448ad349c422186490a1a13c42b447e38bd20f8423747a18e8a057463987998a0a30ca3a2c74500061a1c0ae86530cf222042f487a10992140ca2887e307de2044777887502ca1e623f1c15d0e8a1e8428184c90006194c33c92710c961e640b287e28f3319c434387988fc7000c343815d0ca61e84264867112ea45a42f4815f28a2140c27e88810ac600d46e78055035219e41a281e502ad1e863a2912c87270e4c30493448e8b2204001886502b9) (ReplayFast.packedGroup 6 0xe761ce86a48b6f13542db472798a61c9a39ccb07077e1602393d2cb0d691c966c48053109a02cc23380d726551bd63fb8fbc8db700b405280cf28ca1f1425983f68da313fc386453ba7ce14ea1e2cde91b3a0f14a0546c181ca09dc36046cba83a37b40ea8360873f0d7c1cf86c186be07448ba4695843605b476b44c189821892332cf070cca41d233fcf452222108c887466da9ee0a8a332c41f20ed19760d48dec8caf225c8124313a24e0c4c7a945df8826174a2e2c2c523c9167e93b909286f34bcc1bc80348b2f3e0c80a8283203d161e20a849a8ae700c41fb44c78bd215ec2cc445b9e46430421190c4884f016c1fb43a7851e46da1b7c03b007200021a7c4270b2d0c4e211912a857722b47a09105084643fa135d1012196168c885424da81e0cca106c875124106063d287b322964a2c2ef417b899605ec1dd853482df387c45b8878811f19c49ac408784b2116a00bc08f010e005c2818b36811f0d3c047820d010e2cc40038087002e0fa409b820915262ce40988dcf167904de446880301e204dc09c8874811f021c0038180810f005c0b7808708021974003867b0fa246d40478bdb05762832047c50314e1021e1d3827f02de001c200824d0b06194c0478313098e021c1188b84810f197433d87db0ee21f3c3aa87d10eba46d462d82ed257e011c1b7912f074a021c13544c782de10041d3824d18ca023e176865d000e4afc0479372849b05bc200865d002e001c33d87d1236a140c12643a782de005c2818c38862705bc00b8503179506f640183e926f2087c488416f802e131c003816f0ae6140c32e867b0fb61dc40de83a7223654620dec5030cba19ec3eb87ad0cda36341b6836f037a2e0c18989c68ae7131c00b85030a121974003867b0fb61dc42b9911b18d115ce62a87430aa2038a154c0a3013e0aa20b7c0170a12001c00b8503158e05bc63044c7802e142415d8bc6875317b4761434f8a12005a189c575069d0aee2818016841b005c2818c32836735cc2ef8d6705761ce20bdc4cb27fe3bf20b7c65d0cf61f448da8eb918b6011c3e7875505da0c4c3d985711ae636a410687c90266131a00bc007002e05ec48e89bd161e1a043ed87710fb21b743e891b5075205bc200417b802e001c32e867b0fa246d42b988ed02f606cc47e417b802e15cc49d88ed000e197433d87cf0eaa1f448da817b125a0dbc043840082f7005c2b9895f06d2195400b8573127623b4003865d0cf61f3c3aa87d1236a1004043817b06ea161c4bc85f10d9e001c32e867b0fa246d433c8343002e15cc49d88ed080205ec2c385f122c208243ed877103ca1a522b9c0070cba19ec3e891b5002e15ca126cc6d02f628320d9cbdb080105ee1099160802f001c00b81b31232236434087db0ee205ec57888f48367001c0d9801702f6093434087db0ee21f6436e87d1236a2bc451a83a902df04d40b78304849b26e427e89b4836705ec00b8007135e291c5478135041e2ce20bdc017000e06cc0bd801716622cbc3618689046f017c0ef417b95222ccc0bd89b4836719e41a186570bda1b020b7c25902dd06065498b43137205ee2b882130f51023e10481311005021e32e91610db609348894017802e001c32e867b0fb61dc43e88679068619942cf808702f606cc11b818111e60b6c9c08905120e023c48a4181800e197433d87d1046e1f6c3b887d90dba2bc49a48a3b1472291403d816f0302023e25a85e9011e0dac4ae919106b60ec68b3828c846f1d742e29349133a26ac4ae899e8367021c2cf865d0cf61f448da8eb903662f6c27e8180836746d48b082091d7204c475d88e3100623820bdc0870b3e197433d87d1236a19fc1d884fd1549021e2cf8679068606cc043865302f646049a4836d191208c455140878cba19ec3eb87ad0fa246d48b08eb9041245ac36584fd046e15d47ec80870bea3aec45389628d9746d427e8ebb11c506ce32e867b0fa246d40d98aa50bd21b020d9c5e903661b0602f808e836706cc75c43b197b60ec234ac3a905b2093415194af20c519fe46e8ebb133119962828657800e167e33c83430b3d17164be8eed132d023e0c7808f0b8917ee12990e28b9717b406a82e70eca0a8a00bc65d0cf20d0c003867b0fa246d400b85cb22c63ae4564408f96a2053a00bc08f0cf20d0c00b80070b9713f42cfc1e520fd023e003865d0cf61f448da87a50b3e3acc04785cb1549023e003865d0cf61f448da859f0ae213f4553865d011d167e2cf89388b97084c75c813511b9171e4c19323042228da2e2c18f0c8a053c2708511229d023e4ee808f17b116de8cc935a8b4b11143a141178d762a1200bc0070cba19ec3e787550fa21ecc8da87a522963acc00b91812692045a1d8ceb9026a23da08bc36d15a232245634017809235cc2b8865d05da3ae41068b2306260ec408b80168b3f3aec554425184a21e022c3c9730ae73aec200438b871616922a6c63d13e114ee36188a28927124c2e3452784961da2035c57f00d5133625a935e896f042c39244ad83ba309a251c6bd0a99092e2bc824a88d313349b141758d221a3c15581750551116e0319256879f1a2c4344219888a08621cdc6c1096d0e46162845a8683544443b430f813a1b42185cd9129490a666c88854847f0f3c2b9858684631b0c54241db8bda063a0bbc0210162))))) (q (q (q (ReplayFast.packedGroup 6 0xfb429c86a90fba31543448c3306724c7c6338003073a29ac204848398c251ac563440987da0bd462a868918660ce498f8c670cb2000c33e87cf227614e4354836d06c23f7c4298c650d4a318a1f6cc5518ca0fb40718d0a87db31543448c3306724c7c63380030cfa1f6c3b8839d14d62dfc5e39435140d0e766198c5507da31843448339263e319c1ce8ac687db31543448c3310fe194c632840918c61c6c2bb824b036e0fb426b8878881331543448c3306724c7c6338003088e31a433e87d10f6615d42fb88ad0bc20db464b87dc873b50c45034339958e19ac5e3859318c6281c19c840918c10ce62c98c63178e281c10782db1866540460085cf073a1cbc3e882630eda01ec6338df5067225621cec59318c6281c5e38c332a0231543d991490fb61fac3b68c671bea0ce4632848309a20e7463445938b2619ae02f8a6a8b27281c34b859304fe0dac17a869b18aa15dc2fe4593958e083c13f8c61044650c4633866b027e079484b895887c317c4329830d0d3d0cae0b681ea861b190c6dd85f1049642ec2c983e1061a48642318de0861b1a44195808d2a2a035418682a686571a24195845d26cd0cae03c832b17da053a33fcc9f09fa31d2331c26f054d177e32985990d1e193a2cfc6630cbe2d4a22cc48b0f391086324864b025d0f9634a87f70de9044608883e5084a108478843e5a11a10b4786436f86de52fa189c75706250dbe1898a950eae290a189ca29152a2a2a160c02d0bbe0de2130cbdb05b6098213ac2f5123d08760018a7682f7001c90040718bd24c9422c85e9264a23f40388cef0c3d052e10f821d006901c603889111865048e1b7807e80e305ec48888f51b5e0a3403841118b3e3c4a038c6d100e20a5c1b540718da217a4992845500e208749de40718bd24c9436882750d1205ec32982bd08aa11c407380d72712377461b8071122223d46d788fd014a00d4a898111024604946e7858f07ca1d6c48d8007002e1f4c1838f13212642541b780f7100a0b0403f86e30e06052c7f942c181ee0c4c33f842305821f9c934903692371d6c32988b7102e0cf245bc197057622da368c91111fa45642a3917b187a3132174c63d0c961b44a27417b82f617a49928649250614c20bdc5e9264a49c4052845501d2035c248817b0a62374c26c834905d1246617d8366922317a447e86c30c3645ec93883bb19dd24161b5905906cd23f62f4885884a723f41298f4f04aa3c92129c25f04a6433a47ed0ed1e62095c85c48f78c9e45a4095889a91eb4d4c2a892a2862b30a461785f718590b4e16994b9056e0c542e945c78b8e4c8c554820f14b5236602e8057287d180e30185c289ef47cc660861a89bb236420e842b1e190f7626483dd07de137227ac4f709ea45a2475c0d501a60e5a46ec00720fd1c5e28089ea861f0c3c38b8a2691b3421c2128f0a8ae700742b948d58d8206a44a848c19f723c440b68ff0916f25349aa8ab8916b007417c8b648e1f1854387424fa0b641d4127907a80eb200c03a48afa182120486348ad8006474a451d1c324520a9a43bc3e707ae21dc3ff489788ba20ba1afce93281e0d7a445c811006a230487c88549107194c32486430af2075243ec1b7006a087c29341d58cee20440ea803490ef05943f282a10489133e26786c48fcb19dc3f248698166007402a852690ab0be4971483d83f611aa40ec1370a8d20562c9859500ba2302409c1fb26bd0f6e1ed83ed1021178e25a8784881f103c2f18211147d1fde00087f7050e3f123e6c7cd11aa084c47947e585f25182061c0c308d11f8e8d684588faf015442647a18ce21e823e6c2152601171e2c185c68f9706742b4875b0da51f265d5846a87c70ed48f694488097012c0b9810708dd02f605883e301791eb600d802d07ee51923d4c0e501ce18323d0c38d1fb91e668b480348c7718ec952479780664b3a239c05f08e515262a38549188e151c2a484fd186915fe02f836a836711140d940fb81f650fa2a4c5490afe50c44fe457f9582152627e854915790a2e108828a840f15fc103478ba1f21f2a1d0c5f107411b4642e83368a9350c44fc4547a2d601d20f6c81d0a9107560b2836481f7014c0f6407580ea03ec27e8c3f0da2154440740fb80ea13f4627801722b201d400584fd0cee194c33c8bc11106075428180fb187e0574276880e83ab0fbc33b887502ca137c2a38c3f034a451429c878b16e903ee1a2879680db19dc3b9806c80eb1e8402f84470f3203eca2187a100be17c40338679068a005c33b807505ea4a7c1998165076e149207dc6530f42017c2f88765186101d602f85f10ca6184c04f80fb029e075403a87a90f59075602f80670cee1e5c00781d5282e48a415147ad8ca601d402b88c08f53172c69f47a1986617a43298c310eca1504676828d06d51e662848c328f2f192432187cc841b0fbc1ee820c82bb05746e7420785ee081a229c4530b29123624682d68ed70414155415d818605720f5cb9f03d51da633983ce8cdb0a1c7cb427d83fe1ef430f41ed8cda07b406a827c8ecb1b0c5c84443869e110c0ee4755840221d406d82448a4717a44f14395872a148a3a6c6711a620cda3a3c18309f51d1634391a48e8745a466a407180aa01c21c3cba5070d024e43a8092837f1aec0df44a7894e11aa39dc1fb0c4906862ab81a1274d) (q (ReplayFast.packedGroup 6 0x96c78f4093a1e23cd412e90a2809f013c21f8974809f024c09e81bb009e041421b86bb27cd013e02780fc812717a4023813d0376013c28580cf10ea0d240499271006607e40fb843d0866187c6d8861b020a0e8c35d8cb3227e0a6400b833d01ed033e02780cf01fb143492340f78cfe128404140a78cb6167a048d4a304d5011e21f80468107414c87a40478a1a011a03fc4a120e5011e09e83af0fca06ec027850b0f36491c0838d4b0be211bc00b867f0122280c1178b2a808b03640e984210069010e022841901223c8c02380852186010c21a8431218a42fc07b94e70dda1e44a54404581223c8c03f90bf0812029c86380451f820244791803b008e042c8b686e9010501fe0488f23008e021486180451f8203f403f90c50912048c80394eb1f2203bc27490c708fa0e84081412389e2011a03fc04700fe13c4803407f8086024479190c9085a01147e0803b01ee01fc37187030dce127444080470772418c07e8f4913f6070c82890c7092a502c09188c88123011c0489062808f418c02381c901fa457c0b690c5010a430c860847b1e46116c0a8416da0c6159c8318047039203f40be81e282a301147e08043007603dc66d4047810a430c86080470e0a4fcc38a40bb89321abca0640a7a0c6073407e856103cd01a61ae9416808f021486190c1200e05b4a4e8419076611ec05380451f82044c0349063013a010c07e8f4902a23b944fd94e903720c1c8639051217a05cc84c80470176112c3c486cd03e242d43fd8d5f06ba15548fb40bb81fa02843908085017505b60228fc10226021486183b308f6010c07e877b0efe4fcc8b6844b02a23b944fd94e9060e431c82890bd01421c8405dce171f61029e80390c1010a430c0228fc100863c8c01d83ed293a1dfc96f916d0dda02ec7a44085a0c603f40538f91010a117c24393a908a9021604290c4824703948628f2301ee018c07e8123217a0704a2a84790ff2355c85a412385aa1f8430f4085810a42fc021816d0dc6539c7918191024505b604290bf246a1c0c11c83772181048e0d880a7810a42fc0538123218205b486280f3047211d420d8e968247029c048c0fd0121029e0538085217e010c79180ef024613a4863810b22da1ba499d90c882473c8c04290bf008a3f0402190c120aa048c37192350e062de406488af1e920ce20b6c19119c102160b680851f210dde27490c7021701147e0804309e2042a0b6c0fd29e502160b68419086210fc21d90c11e46431407b80850f1e127a0b6c0451f82010c1c0816d09d213c4863900703863d248b686e90dfe0dda1c0c3bb218a121c22e838120c50eee1dd837786ee3c8a1ddd0c1077603cc02180451f82010403f86ed0f22127a1ddc49d08b60dde3a4906282db13a486383772712106424780fd08ba11848628f9101e611dc1d090071fde05b21d0c097008a3f0402180fd0226070c71582ad1192418a1bbc4e90776123c735410ba942401a048c43903220242022c0450a12042a0b6c4f108b5020e791804301061bfc1bb404582da143402240859e46010c37386ff010a0dde7c8921d24325482022c045027d05b60b68045261905b6022915520c5011628181e520c5010e831816b00860f548624043a0c605ac07e804503c2010c0b5879b20c60724803816b1e4605b47e0810b89fa04fa022ce0f20c5010e0858045200e010c85f8f2302da3f0426f86f08217010c85f816b01fa0dda022d063039205ac07e81e0808705ac07e8043083210a40488f2280873e44831816b0086011406c9406808b418c23c80f3008a09fc3778ce4808b05ac9dd90628087011479190b71f22042c379878f0f6e010c38e827f050642641d090ca875b0b3c13b410ba16e172479140459f22120c027909921921614085804508724302085c16b0215011602283ad07a619ac3ba448382d6120a23cc47908ee432c41890c6890703f492341b18f363e42085c0fd0121040e0d8905081fb120c07e8f91021643142f790c108ea040c06b80d5019e3c8c83187f30b25172637385c88cd748d411c45ef89d2040e08590c501ae034c06a90c708ee418c081878102123c8c7c88593a16e164c08590c501da26dc2e445dd852a35d22e4c7190db103f607e90628b27042c86290c9085a3c8c241c10320c5102621590c887db3c8c860842521910e8625890b48217042c831433989da401a179d1490fb50bb61c980ea84c32b1c503833905da318400b8c6704c217d461985dd18022cc42ea8ebf18c909865e3826118d20ce4598932f05e629ac02f8c330672005c2048c6685e729643f542ed86720bb400b8c6685db0984634833916622f1c1ba8ac705da120c503883714d60da45bf83ed05b22bdc19785f505e60e82241cc3308133154344931e87db30cc2f7833916622cb43d78209259a318a1cec6970afe15443df4261940e1aec62a8689073a31841fd887f10ca318c5638c332a02300419c8b31045e173c1f6836914d609845e343ed90fe0e7463088650d76315434483fb18665404386439d958e30cc2f5887f0672005c63385ff18c63154344931f073a29ac1b48b7f0f86281a1cec33916620bb461985eb10fe17fc6318c6525fe1724503433998aa1a246198339263e319c001839d14d60fb4634844709050fb662a868918660ce498f8c67000619f432c87cf2276) (ReplayFast.packedGroup 6 0x2baa0cfc10b0bd6043c063828d08a212f405581d3033e068c6d9838910260e1c82d88a11f0d068e08585eb021e031c1468451097a02ac0e981a3096607ec0f483670c82192c16690a70d0a536424941e99b3e078e3b7861c8347067c2f5810f018e0a3422884bd0156074c9af950f1b3e246402d83871f0d067e05585eb018e117c085828d03a6067c07f8750833f17ac08780c708be1a241468451097a05fc57b869e8217031c2a9828c818f02ac08781d3018e042c25c80e50346067c22c853283a717ac0e9410b8156031c25a84b903f6078c0f481e7105e0d541a9810b048219d40fa410b8216082e00b81f9867a0dbc82d41e9821e1a242f580ab263e1a7c637833d002e0dbc6fb41e38d1217ac41781e30c720d5434f41e38bd602ac06384b9095212cc0fd81e303d20c940fc81f583ea0cda0fcc23d09b507d62768cf883d302ac06384b303c6005c0f487d5092507a60f482cd214d07a63ea836e83c719a433b833d0926005c1b790a6818f17ac23580ab018d074e00d8ea90db5067e0d193b1033d06ee2f5846b0f8a06c607f944082ff1a6c31c9174821f05fc08781a78a560a32087c5eb015605fc44a8273040a080c051828d078e043c2f586890aae07ec30d86af0d5a0d8434d864e821f02ac0bf85eb08a20a3444a82050f06113c087862526363b341028203003e1a242a987f901fe1cd42c8935e821f02ac0bf85eb051a225413980a3021d05fe2f5868902fe1a7c1ab882e82ff17ac31b819f0a5e05fc23584a909721fe4421861c82ff18dc297819f02fe12a425c87f91086188a0bfc0ab0bd6031e9b787c4815717ac3448369122e02ac16e80c707f61a7c1d4804d02fe0aac15180af04de210c0fd862082ff02ac2f583690d12031c34f83fb07520b7448b931f02fe09bc14a883c82ff013431c8369075217ac153891f015e1c8431084b5095207ec192893f067a3722063c36901560b7434986bb0d860e0c0d380b1018e06940bf81b10f7a11240dd824b029506ee1b4817f0d2602ac35d86c30706069c16e891703621ef422480b1018e3f7c2f58689037619cc4ab41bb8d120da498f86c30d7605fc34980ab0706069c05782dd122e06c44398c6f002e19fc3de844901620cf41138fcf008607e427a81ff012106e619482be836302ac687417f81561aec36183830d26069c1b482dd015e09bc68780ea818f0da429a864d080e135a055c91706d217ac344852b089e031c0bf80ab0d3d05fe1b48639009a3ccc8fd91750fda02bc25c817e8157113c48b80a50156154c3de40ab818e114448b852b014a0da42f580ab2312052c01a889b01620b849af826f021f154c0fd40ab86d20aac05580b104e200d2063c917078e1144227852b014a1a241b4931f0bd600bc00e82fd06823ccc8ba87ed0f7a09bc05784b90556204c0dc86930d761fa406388170cee059442a810f0b1e1d0ca15813d2481031e17e8f330d76007401783410fd21b0c0f281b1018d06e634483fb1fad06c617e8f33003a00bc1a086890d261aec3f481e526c2205c33b858f0a1a08ea0d3c36905ba17ac344846b0f92198c0fd417f86d217ac15382ab26be09c444d417ba002096481040e3800e36a2067c5eb0d76033c071862482db0e3417a888e81c71fc4071839302be07ea08dc22f0085033e06780e3802e4cd448940cf92160e4c33887f1096a128c2a580eb021251e2035c40114c6235a034c017000e100433c89030fe20d14067916b214e24343e685710bda17fc48a867d0fa21f3c3ed87b322761dc40b485f500d601a44808371175243d416c9417059501a600b89030802033c8b5890d000e19e41a290a70f9a15c43f885ed0bfe245433e87d10f661f3c89d81690bea01ac32c8da911ae082c3f7816d06da0e247f0853901c6440c787806920ae086418784c5023618ba0b6c2f50fe217b42ff89150cea43d419886a309da44220b4c6a7020617841b6890104ca09d2067c4010fe20824067890d044615c42f6817b0bfe2452067c679000e0d1473d8e7d002e19d448187f10aee1c6c432805d122a19f43e7913b019e17d4353810306da24047ee82f503ea0de2067c71b00ba15dc36b867500d616e42dd82210772033c26a814a82a328cc4f282f113a5048e324858f09c1042e33387d482070dc445640f98f7a378205bc54302fe0b5479c40158a16005400180b709fe283a05bc015016e010c28581bb000619fc2d18881009e19dc12b8f3b057203e200ac123016e010c183804f08323d0408580151f32040c86c4123809e053c05b80fd11021f9433b865300aa21d41a491d110224fc419940158216013c7a080b7037603f44408043060e160c20c81f7257621dc7cc90fb00721b641d386e30dca439c924871f056208cc00a83d28217042c0b38161016e013c90e88810fca0ae40b48d3720fd042e05b88810cee0ae4199410394f61b6205bc8810ca6040c2bb80fd03ea02dc027814f27c21ffc38d410381fa3f3c73f80db03ea21dc93880fd1f9e39fc06d81f523b23a2c325944f110636d40b2805500b2039406a93e90a460cbc1af81e9034e055a07ec04f12ea45648b585e907ce03f408183af2a42114c0b287548207013c07e91590af645ac12395210a160cf207ec50b054a151c0058a0e819f21e48f240939db60cd404980cf1ea6096485940cf84be))) (q (ReplayFast.packedGroup 6 0x2b1a0bfc50b06220052060c17f039a2b944d085cf018107362e689a082ff05a4572801700ee16740b4817f15ca2bb43e887b315ce2a9c20085750bee178408191d304ca002c1b6827482ff098456080770d761a1c23940c18a162aca03bc07702d22b9203bc1cd15c201dc0bf8adf03c61aec2b7820915820304569417f80ee2b04569817f088d01de0e98076839b005c00181cd15be29044d087f503d21d64553838d05b6002c144840083d307344d08a4115be2b9c32c8a63080107360e6871a83c72b4c03b8adf080215c4520800b04ce078c3da85a50bc9078e00381e1a6261a0203bc00714821004005826715ce19641308ad303c22b7c03b867b03fa4cdc3e841e184c22b4c5608ae7000e10040e6929703fa111433e87d10f66420c38d8ae083a72b040428ad2839b2b040e5c3e904c106ee1c682f51b06340c624413786d20b94331410f80b625d2070cb451b9d01d6125887c8017002c03a850b021d002e1308a9d00ea145c5cd813700162e540708a9d000651ac52a8847275619f45cb872d1739002e03a85171736000c54e8b7b00162e5c1048834826f2a7403a85190e9d02ce02b861280eb09840dd8b6b0a022e6c4e585d701662e5c32d867b0fb21b740e582090a8e01d409b8131132624a20e5ca9d0a022e6c5b589cb0bae02cc5cb865b0cf61f448da8305026206ec94b8b74816714045cd8b6b1396175c34087d1236a2a742808b9b037615dc0598209039619d418082eb056a2e2a0e5c501021d06ee5ca816917362dac2e8868103761f42070c7d101c24af20ddcb95153a2dac4e585d504261e947598b9882d31404130410f802e2e6a070c213139502de19e804280db150c835850901c201b4a3484a31d5e19c405b84ab0a861af49c6870c81c3150c28280e081a33ac420f8ea080db150c35e80d1271a141403640f1868a0932068c8a71912072c2a182d5072e0a3467640cfa11e422420f8f12816703c42a3406b810a0ec2034c9070a02244c034890d001e242a034c679122601ac034890e80d710042b88913002e240c9d587d10f9e1ecc89d80b3122a01ac2fb8168816710042b880070cb6450c10480cf0a9101ae47989130cb201aa007c0b30ca617a40688765001e1b0c0878ced00be12bca0f41b9a82e1b120d8c1b108fa121488f41b1a23a11fc892416382c61872068c50701a202cc62140d18a12003c1a288dc81732f542ca40b3801e12d4a3c800f080a12d42f486530d8602e48b580b30eca1a7c31d86450c86191c18685df01a206ea059c00f080a02e48b584b50d86017c0dd85e9037206c424880b30042043c9ec41b9801e1b0c25a84050bd2043c22640b9801e101425a85e90d8607340dc844d010a15a405c836a837312d42f486c3037107360078405096a17a432986c30eca11340dcd2190c49003e00785e90ca61b0c2b38625248606e48d08297150a1a7c3679223122201e20dcc6c30bd2159c9218625001e468405cc29707c1003e00791590c7a0e6c36185e9001e159c3128109248630f4290916b0171069e18a8c2f1776547c5b7400f8a12003a0bfc08506d5003e1a2800e817324dc0f084a30c19003e2b386c3001e17a430d400f82fe34dc2f4817f0b2a45ac31e82c90bd2194c36191a10722501c542800f039a02e43d4417f8d8617a430e85e90d8613048b5817f0d861df40f0417f8bd214ec3d481e0821f15042b540c78bf63cda055c2090a91021605580c70d2e004c042801f05ea25440d38013003e031c34b80ab010a0bd436086c30d760e0c087817f0d7e17ac23384a903f60c946378783021719dca124085818e1afc05586c3021e1aec1c186970bd6004c0bf808505ba11b40f3886900aa082a042c0c70d861aec1c1810f002605fc010801f0d7e005c0558697089e0a3425e89510c960214111810b127e07e20bfc0d501a602b4409410b90e607643a040858bd61c6c04285988027043c05580c70216004a0acc9bf13ca0dd4519410f818e1b0c35d838303c60fac1ec80ab0d2e0fa41ef81b9006a0bec35f8693101e042c1118f33232605640ff817f03a63fbc4398619021e09cc63741e3818e1b0c13041d38156031c35d85eb0f8a4f9c0bf41b9805e130a085c0c70d861aec34b869301560a341c1810a821f0cf40878233213e429c12f8f1a82ff17ac25c93b908d5042e268855308a212f417d93fb1d0d031e48b80c101561a242f5822307f6042c063805d0442088c32984d10d1213aa063c0c71a91042e34480c1015617ac11183fb23a2029422784bd078e042a042c0171f9e043c19e867f02fe08bc042410b84464164085890503720e3435781e90c3506e60cf931b0176078a0cfc65326d5042e0fb8894818f1f5c23640c18182031c085417f802e2d1a087c0171441024604880428217030479e91930216225c4ba410ba2d617ac98d40c7834a028429340c18d1217ac055810f03a6031c2278451051a12f41e3817f0216067c06082f51b660c941c481b909720adc30d40c182fe0a341e385eb0e6203042e280610b66186a060c5eb0c4a187425c80c083eb29344ca897f042a26ea0cfc0ab033e07d400b821906dd08ce25a87f4843319a43ea41f58bd6043c063828d08a212f405585c70a72113c0e98db306da0e3419284b90346189430d82d90bea0e9491586aa83471ec45158a8d041e) (q (ReplayFast.packedGroup 6 0x22a024c5ed00de1404058805f099219540598049003e0084029943f02ea20a42c0805b1a8204ea02dc049003e01bc02f8053287e0aac3ef826f00b613f405982a90a0219dc435838b0ebe11bc08840498166017c154808b09be0124087815b0cee132405886551dde01bc8df85811a821534120803509fa140402f85ff068a079407881871756512c83f834f00d6000c2338bfa82b702c40248eef0166140409dc3452271043e05880491dde02cc02f86550d3e043c091c6832271043e02f804901623bbc2be803300cd0126059805f0116137c27e83070dfa1c8c37d804900ca043c1d5927f18261b8440381190e0a1b240f781f10e124724388410f829e1a24343868d0992043c091916700f20c6431f80bb011209a2091c14f0d1219dc26484fb100245fc03c92a706320224389410f8df6053c3448677060e167408784fb22fe01e418c92050e12022437081ef0e260ac46f5410f8d12190c33b84e922ce01e418c8f8f0b8503ee0a792cb00f102ce27e80b3134a05dc61f40b389da203c3b9406f8a0601bc32a867701621324059819f06ca059477785f100be03ec27081230552083207dc0b30caa19dc05884c9033e0d940b28eef0af6504405ac13b00b2043a059c50309fe190c92d850123ba2d8a058c64b016652c428080b501660be417b82f5016102d628180b302b60be417a815d035a02d417b822700aa1f0418640b585ea02cc17b805f099213842f680fa816302c4281813b1dc502ce05982f705f2057c04f80350c8e08343cb83d905ea017c2e580b482bf017c05982f705ea184c11382f90c8e220410640b385ee0bd402f805d016502c602f84c90be602c40a68059287d056e27e850303c904460f28345049e41fa07cc7bd0555022e8fa876b011503c627f8501003a03e428191dd09fa07947eb865501e20d140af90750cca41fc82d858503c503e60b282f900620074014802f00be19540ad80f910aa222c2818501068a03c41508dbf06ba0ed207cc02f069a17cc170408d82b621542a285590916125424c80d701d214e40bf90f909aa0be400e8029005e04b40c585030a1e462c2b980f9033e023428182f9005e091489f836d0222063c0c2831500063f84605418b82b621540bf90f90cee062c3288501187a22d20c5c15b003a05fc0458165068a22dc001907e82ff13fc0ad850b0a0a14341a281e520fe000c14e8fb281e3059417c802f0cee03c474f415b82b60dea0afc4d505f21f940a78d4082b7228417c802f005200c426a801d0a1a09b40c58653029e067c0ea40f98ca60f6c11540cf84ea01da049c1cb0d621aec33882dd019e34b4049855129124e342174093839605fc44080cf0d7617a413580f9021a040411b82cb0a8e041c432815f0ce21a1c329861d0bea4564324864b0f0e024c0ad8501041a140c4c881650476137c1f242cb8d0e01748e88d4b041a0fca11bc687046d03e6440815f0d621aec07c88810d76057c0bf81cb019e0b2c43285e90c364564325857b0f0e056c28083ef0a060b520adc6bb0d0e462c1fd815b06d50b2e0af86b10d0e194c02e858f05964f843de820d239d033e4ba83931102219417680cf05ba072c2f4815f0d6205fc33882e9061e0c443de905928490c46440839310ca0bb406782ca861f1a1c35d838d0afe0fea186c34502ad0ba643285e90ce21a1c32986b90a020c341659271077a0ba405d84fa861b1aec6fa831b062e1d32178c57907950bb61228e7f098d033e33882ed019e16bc04740cf91020b740bf826b021a041c178816102ca4b2c6fa921d019e07e2178c88105ba19c443282f10176153a178c88104d604342f486bb0c390bb6325927085bb220443286b10d7605fc3a584170af249c20e5c8810726057c0fd85e904d60b2c07f81cb08dd0b561a2888285971aec6f042c19a9e354434f42b987e20fdc02b833e856f049c97941a7834e19fa15ad30700150a5e41980eb0d660b1c310428983ca044410a4275a606002a139c24b0f2d08ce49b823281bf19dc06f942484e3249427e800a84d71ac40af82ec84cf000c33d426580061a02061c08501864a5c1f4806b0e4a461c00842518c5a0982126c947049a144c4a1424d929a09344a781dd001e251a126c931000e19f44a08309124602144a2423d84761404471423b91c623bc11e88f11b561f443d287cf0cb201a411d88e909fe08542e888ed0ae2452c47083cd0c5a239404288da847b239403688e68477003c4734239841204c44018546819f079426e80ce8467071c128406b80d6102a110c655044106f644681bc810f1d1c292403d807a021a0f6d50b03d9088634483c484331a2c2bb86530be206dc05c876906f20bd416042158e2e07e64f4818f93ea27b410a89f703f227d400389f5042a27dc33e85f313ae27b418489c50d160da40c789ea842b27b400781dc83f3261400781e3002e08744cd41e983c6003c58b41e383c62db45fb8085181d078e55a81e3095a2ed41b885a90a1e25220f1c347095a309411680032652300c09a85031291074e2fb9320839b0a3c30e848d0c49058e1cc88b306d207fca1b816281834ebc5a3407795820734572800700ee17b40608ae1154e209456985ff010a2b9c330800a839b2b040608ae100ee17b40e68ab304c2146c201806903ca2b7c4d087c700f6175478941cd89fe) (ReplayFast.packedGroup 6 0x43e8b492c681f307cc07c40fb846a4a4407cc1ef202a0e9c7ff40cd84fe0332076c59d000e1762066c2c90c2a120423b91a109e2423204ec47d090211dc13f82db013a0334076861501f243f481990ad2242095c69090cc81f311dc07c825709e2410a07cc4f11ffe40242da8e8a81db03b480f84f121d503b6076901d203610d46f490210b6a095c80240ed801201cc27890e51cb2139c1698252819b0274240848500c2408c27890ee80c3120423b848508e250a49a380cd04ae0184822910721623484869406180c2402c27890d0819b411c2789126816341142789122813b01cc2408477090a082412e809d21e250a49a3818508ee121423880612255027612e809d04ba08240bd84f121d9027630a904309e2448204dd01d20360f046774099839e04940a94097840a080c9f8409588fa12048208de92071023649e896b011a25ec036896e811b0234138808512a90236477806906e20bbc41b88ff068e1a844b0804509fa0e641a1879e8117060c1a24071811a221c04680710116001c0558098811b01c40458007012a02346b94095812a1f4407640958eba02c404288a480e301c4461800f117101c6045800700e202360f087b480e3033407c8893011a221404580170cea001c04e80970136194c2bb916b0dae01c434582f5012a1f8c87085dd1f4101c60458007013a026c91b90e116be4cfc03840958d1217a42bb80b90e3645ac329808b002e19d40038095013a026c17a83bf1196102c0fb90e0811b022c00b80cd01f2224c07d86270c56099c3e8875d011a100c086c00f04c10236046809b118e0d2c4248085113d03ee04e809b0bc903e604e809b2536231c00788be819b033404580f3802e03c60078092819b03c444980ed0fa21ecc3ae808b002e027404d88c3019a15d41c689810bcd03c60458017271e03b43e8875d019a025443240ed8116001c34040d784122072066c82720e22122059c35b00d502c62009071109502667598de51ae5023642b881b0136026404691a71076021442d408d9036217c007886104261ff2045c08b0a020984283808b917a003c46288990caa233c0468d7310321ee41188761011502a622f8dd8811b35cc3dc873f1016025c04d828a8117213c838882a8113005c001946b00ed019632a852480b30ad403b405380be076a020cfeb20fa070c7d981131f16025c83c847d0082115c076810d2736041c83690730dee0acc7154041a0f23fac83e81c31f66044c0328f8b0082055c83d80f303560ab405486f324de0554029835920e5014e1bf8373178501462808045002e140c27e84ff008a017c1a181e500a6507404485ed0d760164a66811f0f2a0142044c01d00b3017c2f686bb299a1594495405389fa079402283431e7a02240298fb300a204d456d40538036007c02f805900a6184c0bc805f0bda1ac407c40898caa3cf427e804509fe017c3a281e5068601445fd91dd2422280a03fd30b055501be1cc807e80b7011400b4051802e25aa024c80d023620e2022c4ff0a0619542648677016201bc02280490a02014424981af0da501463cb87428093012432a8677008a13248b4806f1122089a024c503008a01bc33b84c90c86012402886030112533c2704051808a140c264806f035e053c02894cf0632532c2704051808a140c2648049016201bc0288031035e00cc34486430d0e1a3c345867700be170c74d94c31a6a0a9c27e84e10a7a183c07d886a80a3132402d808909fa0142044c6890c8619dc06b8e57029e180c18c831d0199016e3218677099213f42708051299e180a028c6890d0e19dca0a93db0c7e4ba443581af01f5012600486890d0e140c022830709920ff4209841522fe505402484fd09c218fc90284f1182606bc93086fb0ec6053c39586e1063211f408c88710e12022414a829f1dc21c4c956926480931324022889100de0fd4a0a868922fe0ff400486870a060c1c27e863f04f213c40d786fb0ec61be40a7872b0226027418c81c308fa21c43848089052a118c7708713249e4992022c50309fe17b40248ee300be0aa402880b100de140433b84c90caa011415591f500ae016c34680f11011016e5b1869e808b017c154806f0caa016c8fa853d008a1a7c0a78089063201e2022c0510522081c037853d00ae03fc8fa80b1009213f42808677099219543468eef1c3e20241fa816508c602cc046808b008a13a49e985bc811702c43468eef0a9a022a046c08d0b0d02ce2d585ad0221016e264804900be0144058806f0a0219dc32a87df0586016c7778e1f0d3e3bcc035805f2906022c6a0834516a20b9c5d582bb049a02cc6df816709da126c35b40b3864e34dc37b408b8b7a13c4091405b8fbe0b0c34586430d1205d48e483e3273e2c1c8bf811480a3012427e806f0a0202c433b805f0992195402d85f31dc60534234808b00a23bbc4b685811d1208043ef82a308c602cc0ee810f02230d14a908288821f19dc110841709e203a407383370a5a48a2059c05b00a20124234806f01623bbc2c082010a0202cc278813a816702cc028c04900de140402840b380b617cc0248ee308d2017c264814d011602c403785010cee195477785811d121f7c23183450575016e02484c909c2012403785010162016c028c49300a1016e33b86550e723bba028c05f09921a3c36984e100a2)))) (q (q (ReplayFast.packedGroup 6 0x5092009c67b0fa246d49818b7c801b084c4e4400998be002427f8c168013286c0048c930bae1a043e887a5001a322c56e82131d663242006c00f190900262808c5e800b001414282871c6d00166f782831be50006006800100621854279848108e211f401084f104fe00dc00980050072002401d84e705a500ee29c84710012120423e802109e200dc13f8013000a00e40c1803b0b7e184401f93f1024e054c39387a8807f0c6c689808f0f52054a01dc539090211f4010873d039e13c401b8183007622ac089403b890211f42788567022500e66918e4305063962009c2cf05be09dc00f803327b2004c677403784fe439401b84b1000a19b48524037a1ca09fc86b8f19050202a4852402189e243a4010801d024e04a42798ea7001209fc327878721b60a0c4268f9a804313c48748021001213c48748ea709ce13cc01b90db05060a047cd90ab013e01543cc403789e200dc845402180660024278827f09ce13cc01083ad21b500860108ea704fe0a0c1408f9b2156249c1788a96806f07244314031800213c40068001006209fc29c8485090203b40028f9f21be0a0c14290ef090a12048578bfd222e185c893842b006e4c94112403788e211542598061042900c629c848509020024076803708e209fc278910100624f6422a8085012e09ea018c03300620f2413b80e502a500de2788eb480030034004847d09021214238827f0002410481c8435078202548b884e5000a2ff48bf93891b2609fc38d808510da3e14111900280030034000827f0a72242423e8615203a40fc12f8122800300342408001006e185480d403784fe0462000c00d1a56003429c84e5000218148bf883f0a6100060068009000216d42d8859d1fe600ec006800904fe00dc6b58fe5007e00e47f3403f817e09fc94892490dc602042158fed124e3dd430a82831fd100de12b825f0c2a4012000c5ab0b620f04052827f000235dc7d493cb298e13942b18039125d00061e08435006e182c30a8fa7007e0004080845f08ad00fe13f8283050e3e942588fa2806f13942d585b10782029413f94c7006e19549e585630c2a086c01cc2cf29a100de13f94c7031a10d41e08037271253ec01f8039059e4bdc13b403f934e38f201cc615043500de22e9472801b026c004847d090211dc24280bf019609fc29c8037204e40ec8229033078200347d580b1013a00e401f8f83205a118421884df28e502c60c683c1014a361c13f8de9113a13bc27284ff01624f2c2b18fff25e205047c1801f050a0a1c80a8d85203d02c60528d8722f61cf408f856329924bdc9d1409d831a410c6c380090b3a16c42d585b52796402412b80fb24921b8c040842b23b640b2006c477090a4114240903308fa40ec6c3800904fe02747f8800d0b560f42006cde9113a0f448bd80b1054a1634006846e81634e8c00f91c726bd027623b8485208a1204819847d207602fc06584710a7202747f8864b0c82193401d90431b0e002413f81c7016216742da900904ae03ec92486e3010210ac81688f71ffe4e242308f83050e0a1480f901502121fe2058c64b0c8219346c3889d038e45fc9c494fb010a1e2a04ec64d0782362a01bc4f10012120423b8485017e032406584710a7243f48918cdd1d5600dc47c873d021e4fc201bc31d06360c5c19090cd013a0c1c0528eab001209fc27392e927e217e40b7878722f600dc89090dd04ae29f47e1846111623e7414290ac813b44348668307022a437404e81b50e524cc41c286a10c1a0b240cd90ea813b433412b91208137120423b8485013602c404d80cd013903b627881b0819b121424084f10e16424204ec09b013a1204242903908fa410421a9047042a10ac5fe902e8137027423e84810a72033407c811101da406c21a9021203a0854215901908ba026a076c47104fe03b4484812382463e04493902b086a40fc2158214824709fc14382831ffa12c480940ed84fe03b408cc119202212c40028ffb050e3dfa08cc27f05060a047bf80a91ff503b621a83c119822ff47358605107e3fcc0768fec822303e424081110e1613c483b40a980aa02a2088c0f9019a027423e84810e160444278811384fe1e1c834908b20de0a0c8bd845f1f19044627880090222060c385847d090214e46ea908b20de046408993f082331c2c6ea818300124fc415b831702a60d0c2858507255e423c22e80ed210d045604782d682270c5c093834302a64d343d4411183060c6c9658a65024e4fc207cc0cd013a002423e848108ee11c429c80f909e243f466e8eab21d6060c27384f30222193c087c10f2119044613f87870e7a43741418f9d04664232087c317024e05c207cd027207640cc07c85ab0b62410c80f800909ca1044076902d021e3ffc1438f8322d614f2087cd8704fe12c447b85971bae3bf48f440fb846a4a440f7901509623ffa076cd1b08561bac3c980ec81f3410c6c3901f001209fc44e8de9205a1064285850d09de139468d83430dd6000c3c985db0b0616147ff84b1152e01542cb40cd813a002423e848108ee02fc065827f0c2a0334813903b2066361c27280fb113a37a442e902d0832142c2869009007e0d0c07c8081060e32ea07dc61509ca13bc1e090431b0e0b2400480730b3a16d42089009042a10ac81680fb24921b8c0878fff26a246848b5826d1181) (q (ReplayFast.packedGroup 6 0xe6562930316e500de55f9373164900c635a84990d6500b63fa80ce80532cd415c401d801e05a200cd1b526062b0200ac017002a006c0db85f1067a006433f8247009200a41cc88eb0d7619bc038801d012a192426a84d30296165200ec5f1036e006c00a801900520cf400b82470cfe01241cc866f11d601c40e886b1002632dc0288687003a194c1e18417076e1354097850d027d00a619e82470086005c33f804900be4d4c25080f721ea00c42d090f72986125c3de82a321c6082412a80c8803b0cf40db800f0be21934320864b29fa0bfc2ca94b10242049c0cc92c12802105c17380e70135006600b8015003606dc2f886530aee1c6c8b5906b0ce6516400c80b904120e64250803929964f5c440814b06f2135409582eb1cd614dc2818bcd23562b6a00ac01b036e17c432980150082007406c80e501ce075c0ec8553264e01e4014802d002e128419e8243008643d4018857701720de2018c7a90cfe168487b402d8ca620540858577048900a635f86691d96138c166819f2a3500760208015001e00742bb94590aba1a24018401d8082005400d81b70be2011c00e90bb0af2010402f801b036e17c40148017073203f4033833d281603da014c0450be2006c02f81b7003a166c46c943f0082005407e80671772042c23192290176187a00ec04100be005400d81b70be2082410f8047003a00a4016809f015200dc451810b002d0076020801b002a17c40db801d008f1afc334868509b613b41668337245202ec30e401d801e00ac020801b036e003c00b8399048e0cf400e84a10cfe010c07b824b00ea43d40538495082e011c2d081510f7a031a020c01b036e003c2f886bb0026024c2ad86b1002e0b3412183970ef21d6433f80490f7a008400e401580be005200ec0171899005600e801480771ef4010401d8d76191c0ef40158c9a003c00a80a1014a036406e85350ab9005600780150a1e0074015833c803b005428785f10c9602e4a5885950c8e006c0db800f0a1a007417f8075041a050c0b0862900760cb40ec9229015500ee09e8197025a14fc267401d85f2005c1cc84e90ba6091c07b4015803600741a28039076e00540278121024e005c1cc84a10cae023201cc3450036003c0f28039002e01ba00ec647195d006e0db800f0ca60da4058801b00760074320864b05ea0bf4a58833b076e0f746f88524803b00741b48f330076194c00781b70162006c34585f104320d7c020848b096e15743de808509a2216429a8ddd034a0d141db80b511be487447384ed0ded01060db83690ca602c400e801b04323ccc0208499187a007424c8495036e0da432980b1003608641af803b068a024433f80170cee4f92020c36904f9006e051801b005a036ca8180ca8077003c2818260803b0074007802b808a098200ec369036e007471882471b22086200ec017051a02c41b481b70be209fc015916b01fa42ec2cd82a90c92192c31e857900960b9c172807d073e0a4401d801d008213ec55586cb0a1e060c33f952102b2020a020c41701ce343c32e403b8af218f43258649001e21d401d84fb09ee105c66086bf01ce11ac19e8ded22ae047c020404b86d20a8c155940104de015c27d803b95560c2a015c017016217c404c802b043202fc06a80e501d209bc09b803b0af209cc69f94b0807700ac10f801701620da434585f10ca60bec0a582990fd207fc0b18125023e187c35f851f08ca4ecc19e84b3009600ea05fc0b1002e02640158219001e17c405f81cd0d7e0cf40608042817f00ac10f80b106d206dc2f88653073e032c32686410c960bf4a28827329620edc59484fb017e2aac98e83628133087c10483690d1606dc2f886530b060b94147839f0c9a190432594b1019a032c1eb83b900fa13ec555836301325074287817d0cfe010ca5180910192185445d811b03d1032e1cf864b0c82032c1e740cd86d21b1c10c80cb9db20a62064c9bf135227948d48a32817f4e4c0f640b18ca6045a054c67f10a2234c468882d0152219a055d1d5037102a632f81d2813b2a6411789a8813705cc0f3803a812f155c047407b80f62f34130800f17921ddc552407b84c214844998aa50a3a2ebc5e5800f1792276403d85d504263acc3d5873304c60b641308569177d02562ad85a70dbd0226007808104c101c603886bb01d620cc30e82c70d65020635d85e90cde02041ce94cc8103003c04980170a02320a03ec75b2a2a166a038c6bb0c0e22a465f403d80e200f2030c07100f901560388700807f01c4947403b8dee065c0464039808a149201bd27d048900c6268819e804b017c3a240218bd61cea006c009001a00840ee84ff0a0a0982010c00f181a142c0078c8280271aec30482e50c390036010800d157e2dcc05582ef000e4c5a006c021004a077435d85eb0966001c006882115aa17fc56b93ab0fa2100496d8180801b13fc00385eb00622e3442285ff171e196c006801280630bbc2f58c57111228142ff821305263162012c021006e19e40df81f910de2ac45b4886505de30445ff865b0b9a00940de4021804200c40038017071a1d6401c840f270a02242e08a3e807329e45e98c87142a0bcc3b64031806200de0df886f14ba2ec44328c110cb6001c96982db042900c601080f304461522010c679002e0da460e8f2b05ea0e34338872d1d26) (ReplayFast.packedGroup 6 0x4cc011404f809a005c13287d1008e000c3d2914b079a50c400491b5260e04c46e7803700f60c24508404d802e09943ed800d008a00dc63c8b8505c601ea024c0450019009e28684ff008e005c13287d10f4a000c0068679009a02f40148345009e452c2b483cd230601240a78026809f46d48c692bd260e084c4e8404d89fe0982025c2650fb61dc45d48e550205011e03b804b002e00342f9803b008d012e02f800c8093133414d8568808f0114562402383661c1a006c00d008e008c1b580090d12009a023c0170006152410482650fa246d43d285830b1237e43158301158619d455f83ff157900362c18023002e003413240238012005c17a80230ada021400b82650fa21e94001854904121622020cbe5008e010400440479932010e0368008808332c464c8a2900820214628404195d22e843c69405151617b42bf803a800300040dd403f80020afa01ec0010f9500ee0008764807300043a240358002045a014c0010461009e000819c804b000415e4023800217f200dc0010c9d00363e891b500590026011800d0012006c28a8c5c801b0024006801b0a0e0232004c0250072315c013801700520994012803700120c2400d8001006e002410e80348053009403d4027958a009600d8515004a00344a94025803614540008027002e000c13287d100520c7c3ed801b001a24d447d823104e20b8c01280088053006c006851500d1009e00d800f0036003428a8966801b006c01380130a2200a40138013001a13fc562400d8076009c0068013026a4bf427f8a048077009c009801b0a3a009c00984ff18b900e6007801a804f009c27e801a804f2b140118c5d0002006c0138037001236aca3787d10052174418f803596fa08c453440298036003c62b40238a0e006e3dd801597a2320c00b8265002a0024184800b04c201dc61f801118fa50c4509401581e6005c13287cf0fa23204013807718fa00140718571002a002a008c01b016617a406183e9252e04e40084015879a0942002c001006e1aec00b838d011e0bd49a286710eb20e2c0028549002a16dc41480510f0e05b200ac001150a0ffa002c0010ce20e34047838b1e564d1441986070eb20e4c17a86bb0d1617ac042881f03f61e1498780ad1a920f640008f2b05ea16dc414816d040a00d2000c039000200140ca803b000a000401186530d36194432a8699035e47d4155829d0052005201dc005000200e40ca80010d3206bc3e3854880730004220804c8053000432a8189027d00160008023000a110431a4005800a1944032800103223722002c6510caa013425a8e7b000e30ea000c0230c6a000425d804a8003001400080130076194c32a8005007200a453a802319a6331c12d8cf28073194c32a83f10046118c31a40298caa194c0028a75196a008c669869b0d32331c15587a705620abc6658783199d00062748000800b000427480050026194c32a83f10081001600980410002008c32986510caa001472c804d0abe118c2928d2302d600a40f5827f050e08a470040298046396412c80431c01001600980010846001425a85611bb5001602686510caa194c34c87ad00261094292816b000213b401186930972117423180470c3a398c6c78ebd0e4211ec74782b3038200f40218e108003000402a804d004601246e280010caa194c01c80550c6e18c4328804d07e212d404383b9166a118c22e88cd003e008c34d80290ae614bc31c804911aa09ec002804f0a4a05ac6828de304be07aa01cc0010026013c0268055007210ac0248de2807301246e8400180aa013c026843500020d443858dde8003008c34c86930c3a10ec21a84bb097e10641a8814700ba015c03180f50002120401f8ea11d1e2de40e282b3007100fe240825f007e3a045bc86d51a3500fe24080f5038a0acc030400181ea018c74a8eb11d0a346c0e282b30dce208c000803e80bb0c6c08e863280af526c6e240559b920134385804d06a210d4009804f197201341a88435009e008c329869b0d26195434c8d771ca239b4a9483b9166a34642138df705820964143832a809f013c026835119ae10d40248cc2809f01343858cc2807700ec679404d804618d2002c023000a345468482811a21012e32a82608093194432a856722c9011e01180f501de3452021c05d0046194c34d86550d32088c3cb8d1f07f2118c03f404180e6034401dc03b1c52338a01dc41d084a337a01cd2df00a9008e011804d0326194419e86530caa088c6fb836f0b8e07d401b939503460dd473440238c6218e43288023058e0b14a124023809a4684329822305b2194432a8db906de171c01b939d034500561b78d448027004c28382610a02004e00a801309fa2aba009c0130072008c0f14039801e00565598013000e00e40f18261008200540228b16802b00e40f18261002600ec13287d1236a2acc5fa8a5f252e04c400a83048083316c11c84a48077005c009403980262acc011d43103f1005610781f88027305400986891812307c5fd86c3010a0dac011401397f60214009822d008a3022009c87b00260214344807509b2069c0cf82f90029004e2f681dd0d76005403a80130ce20684206803a806f098400b8037094619bc2a58393096a3adc2f5806d28f21e0453784a6806f00dc9c28016806f1524104806d00721d4c3ed8265006d))) (q (ReplayFast.packedGroup 5 0x1aec3438671072603c41c682f5271a479c1c580010d3a2bdc00d802f003e1e0c062803f0a5205b200fc01d1e560e4c33886bb071a00c49c6838b01d603fc019806b08d6007c08282f50f420cdc27c8443160e0fe428b808a803719c435d838d003a4e341c5839305ea03c40208687048a162c6d980df0035007602086bb0d0e00740258671072603c41c682f5271a03141c5801b0a5200fa025c01d0082012c1c782488097007402087370c82012c34e837c8097007402086bb0e6100760bc801d0cde0e3a00ec035009622040fd804d0e1e007402182231db627f200dc1a90ece04ac00d404d808622040fd802c8097010c44081fb06461aec083883327d62862005d5050015012635d87d48037466400d400b80821aec00587a305a23402005c04304c2014402080470016012c05b400b8082011c0028575002e13fc040849300060124760800a802f010c130400b802e4c0c00540179d7e4c0c00b40418c021aec1818008801f003c001c0030081012e001809c8093000c1894047800619fa022c003144100f60018ae48073000c5cd403780063172016c003189900ae0018c3a8053000c5674027800629ca011c003194d00660018c7a802f000c580401180062e1a005c00313a5001e0018a0e800b000c63b800309fa328a001c01704ca1f440028003000e008c005854704123a946a5826100322dd461f8ac10d160834070400b8006001400b82650fa246d41309297002204c402c4005801e000e005800500060024015802709fa311a013c0070cfa1f448da800b004e13f4014402b89fa326a014c0850059002e002800b004e001c0018c710cfa000c53682f300f5009e00280270006016c6384027802e017c2f680230076009c0148037008a00aa01bc003008a2e02015c549096a1b0c025807a80531414003803d00063102013c029004700ac00b400581e6005c33880370d0e001401184a3004e15240298222804f152c03686bb0bd600e425a8eb70bc60dac0578296804703cc002801704ca1f448da803700a200b2006c395012e03aa005c023001a005c13287d1236a009c023807700b2002c09a930301ae08f2023c00f0019009e086800c804700340078261001a003c00b807704ca1f448da80230a92082418281350a0608f2011c011001b000c50e89a3002e09943e891b5001a27349838a09026a1454474400d801a0214004400d93fe000e00b8049002e000c13287d10f4a008c1048eb3001a30e2011c549001b005c0068045001a008c01482608047005c0068045009e013400b82650fa21ecc0068047000617043d2914b079a009c0098217047e46d413f82611082) (q (ReplayFast.packedGroup 3 0x844013802b006e00042f9805f0075000e001802b006e0214008807b28b600a2001c001006e01b400c4001800600540168261000a132c6e5813100020214201803903fa011c22290830f6a466c983803c800700b400a80850006098401c8045007a13fc00985d502920012000c023001200040058687002e3aa4006801b003a0b9c1b58024803b1aec000800b002e3aa400680d3072600844ad8001001619c400b801b1d520034069840d0d5e3bf46ce81452229006e35d8302801b19c420683930019000601a866f0d760004021801b0bd61f54016401b803a00041c786bb0c4a022411191a10092082a000c01d0082) (ReplayFast.packedGroup 0 0x182610a0e0002001c5010003000c27e80008007001c000800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42093 : (runProg 6 (evenMask 217) (s42093,get4 s42093 0) p42093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s42093 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4150 u42 42) u84 84),(R Z7213 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z5143 u38 38) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),(R (R Z5665 u42 42) u48 48),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 Z2856 120),Z6374,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z164,(R (R Z4524 u38 38) u45 45),(R (R Z7452 u16 16) u28 28),Z164⟩,⟨Z1077,(R Z5292 u48 48),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6570,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4785 u90 90),(R Z7753 u28 28),(R u71 Z364 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5429,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6036,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3390,(R Z6780 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z581 108),(R Z5059 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1574,(R Z5545 u42 42),Z1574,Z1574⟩,⟨(R Z2556 u117 117),Z6204,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,Z6911,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4284 u45 45) u90 90),(R Z7246 u116 116),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5176 u48 48) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1824,(R Z5692 u48 48),Z1824,Z1824⟩,⟨(R u120 Z2928 120),Z6416,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4630 u45 45),(R Z7520 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5336 u90 90) u117 117),Z1123,Z1123⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5846 u48 48),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3211,(R Z6622 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R Z4813 u96 96),(R Z7825 u116 116),(R u65 Z421 65)⟩,⟨Z1377,Z5453,Z1377,Z1377⟩,⟨(R u108 Z2287 108),Z6070,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3491,Z6807,Z3491,Z3491⟩⟩,⟨⟨Z638,(R (R (R Z5081 u48 48) u84 84) u90 90),Z638,Z638⟩,⟨Z1605,Z5575,Z1605,Z1605⟩,⟨Z2620,Z6248,Z2620,Z2620⟩,⟨Z3763,(R Z7025 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4381 u42 42),Z7282,(R u1 Z40 1)⟩,⟨Z961,(R (R Z5201 u48 48) u90 90),Z961,Z961⟩,⟨(R u108 Z1862 108),(R (R Z5726 u38 38) u45 45),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2957 121),Z6462,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4674,(R Z7590 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2076 120),Z5968,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3302 126),Z6672,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4838 u38 38),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5487 u45 45),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),(R Z6110 u16 16),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3545,(R (R Z6846 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z5101 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5601 u38 38) u48 48) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R Z6302 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3824,(R Z7097 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,(R Z4447 u96 96),(R Z7412 u16 16),Z88⟩,⟨(R Z992 u28 28),Z5253,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1957,(R (R Z5768 u42 42) u48 48),Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6524,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4757 u38 38) u84 84),(R Z7676 u116 116),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R (R Z5398 u48 48) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2187 u110 110),Z6000,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3341,Z6735,Z3341,Z3341⟩⟩,⟨⟨(R u107 Z529 107),(R Z4866 u42 42),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1496,(R (R Z5517 u96 96) u117 117),Z1496,Z1496⟩,⟨(R u108 Z2487 108),Z6158,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3596,Z6890,Z3596,Z3596⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5122 u84 84) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1750,(R Z5638 u96 96),Z1750,Z1750⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6340 u16 16),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R Z7170 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4182 u84 84),Z7222,(R u1 Z10 1)⟩,⟨Z864,(R (R Z5151 u42 42) u84 84),Z864,Z864⟩,⟨(R Z1791 u43 43),(R Z5670 u42 42),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 Z2860 120),Z6382,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4560 u42 42) u45 45),(R (R Z7466 u16 16) u116 116),(R Z188 u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5297 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z5824 u45 45) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6580,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4791 u45 45) u90 90),(R (R Z7766 u28 28) u116 116),(R u71 Z368 71)⟩,⟨Z1355,(R (R Z5436 u48 48) u96 96),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6046,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3427,(R Z6784 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z586,(R (R Z5065 u45 45) u84 84),Z586,Z586⟩,⟨Z1590,(R Z5550 u42 42),Z1590,Z1590⟩,⟨(R (R Z2582 u54 54) u58 58),Z6216,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,(R Z6935 u16 16),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4306 u90 90),(R (R Z7255 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R Z5181 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4644 u45 45),(R Z7530 u28 28),(R Z270 u38 38)⟩,⟨Z1127,(R (R Z5346 u90 90) u96 96),Z1127,Z1127⟩,⟨(R u120 Z2059 120),Z5855,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6632,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4819 u48 48),Z7834,(R u65 Z428 65)⟩,⟨Z1385,(R (R Z5460 u38 38) u117 117),Z1385,Z1385⟩,⟨Z2334,Z6080,Z2334,Z2334⟩,⟨Z3503,Z6817,Z3503,Z3503⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5086 u84 84) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5582 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2635,Z6260,Z2635,Z2635⟩,⟨Z3780,(R Z7043 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4399,(R Z7293 u16 16),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z5212 u42 42),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5733 u38 38) u48 48),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2961 121),Z6476,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4694 u117 117),(R (R Z7595 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5376 u42 42) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5976,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3319,Z6688,Z3319,Z3319⟩⟩,⟨⟨Z499,Z4843,Z499,Z499⟩,⟨Z1461,(R Z5493 u48 48),Z1461,Z1461⟩,⟨(R u107 Z2434 107),Z6120,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3563,Z6858,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5107 u45 45) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R (R Z5611 u42 42) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2670,(R (R Z6310 u16 16) u28 28),Z2670,Z2670⟩,⟨Z3835,(R Z7126 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4466 u96 96),(R Z7427 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5269 u42 42) u45 45),Z1044,Z1044⟩,⟨(R Z1972 u110 110),(R (R Z5773 u42 42) u48 48),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4762 u84 84),Z7712,(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5406 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6008,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3355,Z6742,Z3355,Z3355⟩⟩,⟨⟨Z540,(R (R Z4879 u45 45) u117 117),Z540,Z540⟩,⟨(R u126 Z1535 126),(R Z5524 u45 45),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2500,Z6172,Z2500,Z2500⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5127 u38 38) u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1755,(R Z5646 u96 96),Z1755,Z1755⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6348 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3883,(R Z7191 u16 16),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4206,Z7231,(R u1 Z15 1)⟩,⟨Z877,(R (R Z5156 u42 42) u84 84),Z877,Z877⟩,⟨(R u107 Z1799 107),(R Z5682 u45 45),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2912 120),(R Z6394 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4570 u42 42),(R Z7473 u16 16),(R Z192 u84 84)⟩,⟨Z1105,(R (R Z5317 u42 42) u90 90),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R Z5834 u45 45) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3199 126),(R Z6596 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R (R Z4795 u90 90) u117 117),(R Z7789 u116 116),Z387⟩,⟨(R Z1364 u28 28),(R Z5441 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2279 108),Z6054,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3441,(R Z6788 u16 16),Z3441,Z3441⟩⟩,⟨⟨(R u108 Z590 108),(R Z5071 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1595,(R (R Z5562 u45 45) u117 117),Z1595,Z1595⟩,⟨Z2605,(R Z6228 u116 116),Z2605,Z2605⟩,⟨Z3696,(R Z6961 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4318 u96 96),Z7272,(R u65 Z32 65)⟩,⟨Z935,(R (R Z5189 u84 84) u117 117),Z935,Z935⟩,⟨(R u108 Z1846 108),(R (R (R Z5709 u38 38) u42 42) u45 45),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2949 121),(R Z6444 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R Z4650 u48 48),Z7560,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5355 u45 45) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,⟨Z3258,(R Z6646 u116 116),Z3258,Z3258⟩⟩,⟨⟨Z440,(R Z4826 u96 96),Z440,Z440⟩,⟨Z1390,(R (R Z5466 u42 42) u48 48),Z1390,Z1390⟩,⟨(R Z2344 u110 110),Z6092,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3512,Z6832,Z3512,Z3512⟩⟩,⟨⟨(R u14 Z657 14),(R Z5090 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1668 1),(R (R Z5590 u45 45) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2656,Z6276,Z2656,Z2656⟩,⟨Z3801,(R Z7069 u16 16),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4416,(R Z7322 u28 28),(R u65 Z65 65)⟩,⟨Z974,(R Z5224 u38 38),Z974,Z974⟩,⟨Z1902,(R Z5741 u38 38),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6494 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4716 u117 117),Z7617,(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5381 u42 42) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5984,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3323,(R Z6712 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4849 u38 38) u42 42),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1475,(R Z5505 u117 117),Z1475,Z1475⟩,⟨(R u107 Z2439 107),(R Z6132 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3569,(R Z6876 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5111 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5625 u45 45) u48 48) u96 96),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2680,(R Z6318 u16 16),Z2680,Z2680⟩,⟨Z3859,(R (R Z7135 u28 28) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4486 u48 48),(R (R Z7442 u16 16) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R Z5273 u42 42) u117 117),Z1054,Z1054⟩,⟨Z1977,(R Z5778 u42 42),Z1977,Z1977⟩,⟨(R u121 Z3057 121),(R Z6548 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4767 u84 84),(R Z7732 u116 116),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R (R Z5414 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6020,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3373,(R Z6749 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z573,(R Z4888 u48 48),Z573,Z573⟩,⟨Z1557,Z5531,Z1557,Z1557⟩,⟨(R u57 Z2512 57),Z6184,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z6899 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z5133 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R (R Z5653 u38 38) u42 42),Z1759,Z1759⟩,⟨(R u126 Z2816 126),Z6356,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3988 u90 90),(R Z7197 u16 16),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,Z7240,(R u65 Z19 65)⟩,⟨Z885,(R (R (R Z5168 u45 45) u84 84) u117 117),Z885,Z885⟩,⟨Z1818,(R Z5687 u48 48),Z1818,Z1818⟩,⟨(R u120 Z2924 120),Z6404,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4583 u42 42),(R Z7491 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5325 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5841 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),Z6610,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4800 u96 96),(R Z7810 u116 116),(R u1 Z398 1)⟩,⟨Z1372,Z5448,Z1372,Z1372⟩,⟨(R u108 Z2283 108),(R Z6062 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3447,Z6795,Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R (R Z5075 u84 84) u90 90) u96 96),Z599,Z599⟩,⟨(R Z1601 u96 96),(R (R Z5568 u48 48) u117 117),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2611,(R Z6236 u16 16),Z2611,Z2611⟩,⟨Z3754,(R (R Z6999 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,Z7277,(R u1 Z36 1)⟩,⟨Z942,(R Z5196 u90 90),Z942,Z942⟩,⟨(R u108 Z1853 108),(R (R (R Z5713 u38 38) u42 42) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2953 121),Z6452,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4659 u48 48) u117 117),Z7581,(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5361 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2072 120),Z5958,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3291 126),Z6656,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z481,(R Z4832 u96 96),Z481,Z481⟩,⟨Z1430,(R Z5471 u42 42),Z1430,Z1430⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3521,(R Z6840 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R Z5095 u48 48) u84 84),Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R Z5594 u96 96) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),(R Z6294 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3809,(R Z7077 u16 16),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4430 u42 42) u96 96),(R Z7398 u16 16),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5237 u42 42) u96 96),Z982,Z982⟩,⟨(R Z1922 u117 117),(R (R Z5763 u42 42) u45 45),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3019 57),Z6506,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4753 u84 84),(R (R Z7650 u28 28) u116 116),(R u71 Z324 71)⟩,⟨Z1182,(R (R (R Z5393 u45 45) u90 90) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z6719,Z3328,Z3328⟩⟩,⟨⟨Z522,(R (R Z4861 u42 42) u48 48),Z522,Z522⟩,⟨Z1484,(R (R Z5513 u45 45) u96 96),Z1484,Z1484⟩,⟨(R u107 Z2444 107),Z6144,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3579,(R Z6886 u16 16),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5117 u42 42) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R (R Z5632 u48 48) u96 96),Z1743,Z1743⟩,⟨(R Z2691 u56 56),(R Z6328 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3863,Z7155,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z160,Z4506,(R (R Z7447 u16 16) u28 28),Z160⟩,⟨(R Z1073 u117 117),(R Z5286 u45 45),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5785 u42 42) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z6560 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),(R Z4774 u42 42),(R Z7741 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5424 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),Z6028,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3384,(R Z6762 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z4900 u117 117),Z577,Z577⟩,⟨Z1566,(R (R Z5538 u38 38) u117 117),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z6196 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z6905,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5138 u38 38) u42 42) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R Z5658 u38 38),Z1763,Z1763⟩,⟨Z2839,(R Z6364 u28 28),Z2839,Z2839⟩,⟨(R Z4134 u84 84),(R Z7205 u28 28),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4162 u48 48) u84 84),Z7214,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5146 u38 38) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5666 u42 42),Z1788,Z1788⟩,⟨(R u120 Z2857 120),Z6376,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z165,(R (R Z4528 u38 38) u48 48),(R Z7454 u16 16),Z165⟩,⟨Z1079,(R Z5293 u48 48),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5821 u45 45) u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3116 108),Z6572,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4786 u90 90) u96 96),(R (R Z7757 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5430,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6040,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3422,(R Z6781 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z5060 u84 84) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1577,(R Z5546 u42 42),Z1577,Z1577⟩,⟨Z2560,Z6208,Z2560,Z2560⟩,⟨Z3651,Z6912,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4286 u48 48) u90 90),Z7247,(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5177 u48 48) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z5693,Z1825,Z1825⟩,⟨(R u120 (R Z2929 u116 116) 120),Z6420,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4632 u45 45),Z7521,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5339 u90 90),Z1124,Z1124⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R Z5848 u48 48) u117 117),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨Z3231,Z6626,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),Z4814,Z7826,(R u65 Z422 65)⟩,⟨Z1378,(R (R Z5454 u38 38) u42 42),Z1378,Z1378⟩,⟨(R u108 Z2288 108),Z6074,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3498,(R Z6808 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z641,(R (R Z5082 u84 84) u90 90),Z641,Z641⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5576,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2623,Z6252,Z2623,Z2623⟩,⟨Z3775,Z7039,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4390 u45 45),(R Z7285 u116 116),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5206 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1867 u116 116),(R (R Z5730 u38 38) u45 45),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2958 121),Z6466,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4679 u117 117),(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z5368 u38 38) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R Z5970 u16 16),Z2078,Z2078⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6680,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4839 u42 42),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5488 u48 48),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2430,(R Z6112 u16 16),Z2430,Z2430⟩,⟨Z3546,(R Z6847 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5102 u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R (R Z5607 u38 38) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6304 u16 16),Z2665,Z2665⟩,⟨Z3825,(R Z7105 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4450 u96 96),(R (R Z7413 u16 16) u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5258 u38 38) u42 42),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1963,(R (R Z5769 u42 42) u48 48),Z1963,Z1963⟩,⟨(R u57 Z3033 57),(R Z6526 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4758 u42 42) u84 84),(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5399 u48 48) u90 90) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6002,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3351,(R Z6738 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z532 107),(R Z4867 u42 42),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1497,(R Z5519 u96 96),Z1497,Z1497⟩,⟨Z2489,(R Z6162 u116 116),Z2489,Z2489⟩,⟨Z3609,(R Z6891 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5123 u84 84) u96 96) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1751,(R (R Z5639 u96 96) u117 117),Z1751,Z1751⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6342 u16 16) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3880,(R Z7172 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4183 u84 84),Z7226,(R u1 Z12 1)⟩,⟨Z868,(R (R Z5152 u42 42) u84 84),Z868,Z868⟩,⟨Z1792,(R Z5671 u42 42),Z1792,Z1792⟩,⟨Z2868,Z6384,Z2868,Z2868⟩⟩,⟨⟨Z189,(R (R Z4562 u42 42) u48 48),(R Z7468 u16 16),Z189⟩,⟨(R (R Z1101 u30 30) u54 54),Z5301,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z5827 u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6584,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4792 u48 48) u90 90),(R (R Z7768 u28 28) u116 116),(R u71 Z369 71)⟩,⟨Z1358,(R Z5437 u96 96),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6048,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3428,(R Z6785 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z5066 u48 48) u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1591,(R (R Z5559 u45 45) u48 48),Z1591,Z1591⟩,⟨(R (R Z2585 u54 54) u58 58),Z6222,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3689,(R (R Z6936 u16 16) u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4307 u90 90),Z7266,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5182 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z6432,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z285,(R Z4645 u45 45),Z7546,Z285⟩,⟨Z1128,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1128,Z1128⟩,⟨Z2061,Z5856,Z2061,Z2061⟩,⟨(R (R Z3235 u61 61) u64 64),Z6634,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4821,(R Z7848 u116 116),(R u65 Z430 65)⟩,⟨Z1387,(R Z5462 u38 38),Z1387,Z1387⟩,⟨Z2336,Z6082,Z2336,Z2336⟩,⟨Z3505,Z6818,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5087 u84 84) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1659,(R Z5583 u117 117),Z1659,Z1659⟩,⟨Z2651,Z6264,Z2651,Z2651⟩,⟨Z3783,Z7048,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4407 u117 117),(R (R Z7297 u16 16) u28 28),(R u65 Z62 65)⟩,⟨Z969,(R Z5214 u45 45),Z969,Z969⟩,⟨(R Z1897 u45 45),(R (R (R Z5734 u38 38) u48 48) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2962 121),Z6484,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4702,(R Z7596 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5377 u42 42) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,(R Z6704 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z514,Z4844,Z514,Z514⟩,⟨(R (R Z1469 u30 30) u61 61),Z5497,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2435,Z6124,Z2435,Z2435⟩,⟨Z3564,(R Z6861 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5108 u48 48) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R (R (R Z5613 u42 42) u96 96) u117 117),Z1706,Z1706⟩,⟨Z2674,(R (R Z6312 u16 16) u28 28),Z2674,Z2674⟩,⟨Z3837,(R Z7128 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4474 u42 42),(R (R Z7432 u16 16) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R (R Z5270 u42 42) u48 48),Z1046,Z1046⟩,⟨(R Z1974 u110 110),(R Z5774 u42 42),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3048 121),(R Z6536 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4763 u84 84),Z7713,(R u71 Z333 71)⟩,⟨Z1235,(R Z5407 u90 90),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6010,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3357,Z6743,Z3357,Z3357⟩⟩,⟨⟨Z546,(R Z4881 u45 45),Z546,Z546⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5525 u48 48),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2504 u110 110),(R Z6174 u16 16),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3614,Z6895,Z3614,Z3614⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5128 u42 42) u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1756,(R (R Z5648 u96 96) u117 117),Z1756,Z1756⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6350,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3886,(R (R Z7192 u16 16) u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4225 u48 48),Z7232,(R u1 Z16 1)⟩,⟨Z879,(R (R (R Z5165 u45 45) u48 48) u84 84),Z879,Z879⟩,⟨(R u107 Z1805 107),(R (R Z5683 u45 45) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2913 120),(R Z6396 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4571 u42 42),(R (R Z7481 u16 16) u116 116),(R Z193 u84 84)⟩,⟨Z1107,(R (R Z5320 u48 48) u90 90),Z1107,Z1107⟩,⟨(R u71 Z2019 71),(R Z5837 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3200 126),Z6600,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4797 u90 90),Z7798,(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5443 u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2280 108),Z6056,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3443,(R (R Z6791 u16 16) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u108 Z591 108),(R Z5072 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1597,(R Z5565 u45 45),Z1597,Z1597⟩,⟨(R Z2607 u116 116),Z6230,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3706,Z6975,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4322,Z7273,(R u65 Z33 65)⟩,⟨Z938,(R Z5192 u84 84),Z938,Z938⟩,⟨Z1848,(R (R (R Z5710 u38 38) u42 42) u48 48),Z1848,Z1848⟩,⟨(R u121 Z2950 121),Z6446,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4651 u48 48),(R Z7566 u116 116),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),(R (R Z5356 u48 48) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2068 120),(R Z5871 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3259,(R Z6648 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4828 u42 42) u96 96),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1391,(R Z5467 u42 42),Z1391,Z1391⟩,⟨(R Z2345 u110 110),(R Z6094 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3515,(R Z6837 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z5091 u38 38) u84 84),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u1 Z1672 1),(R (R Z5591 u48 48) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6284,Z2657,Z2657⟩,⟨Z3803,(R (R Z7072 u16 16) u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4420,(R Z7341 u116 116),(R u65 Z66 65)⟩,⟨Z976,(R Z5227 u45 45),Z976,Z976⟩,⟨Z1919,(R Z5746 u38 38),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4732,Z7626,(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5986,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,Z6713,Z3325,Z3325⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4851 u38 38) u45 45),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1476,Z5508,Z1476,Z1476⟩,⟨(R u107 Z2440 107),Z6134,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,(R Z6883 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R Z5113 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u38 38),(R (R Z5626 u45 45) u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2681,(R Z6320 u16 16),Z2681,Z2681⟩,⟨Z3860,Z7145,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,Z4490,(R (R Z7444 u16 16) u28 28),Z141⟩,⟨Z1060,(R Z5275 u42 42),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R (R Z5779 u42 42) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6550 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4768 u90 90),(R Z7734 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5419,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6022 u116 116),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3375,(R Z6754 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z574,(R Z4890 u117 117),Z574,Z574⟩,⟨Z1558,(R (R Z5534 u38 38) u45 45),Z1558,Z1558⟩,⟨(R u57 Z2515 57),Z6188,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,Z6900,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5134 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R (R Z5655 u38 38) u45 45),Z1760,Z1760⟩,⟨(R u126 Z2818 126),Z6358,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4010 u42 42),(R (R Z7200 u16 16) u116 116),(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4263 u90 90) u96 96),Z7241,(R u65 Z20 65)⟩,⟨Z887,(R (R Z5171 u45 45) u84 84),Z887,Z887⟩,⟨Z1819,(R Z5688 u48 48),Z1819,Z1819⟩,⟨(R u120 (R Z2925 u116 116) 120),Z6408,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4586 u42 42),(R Z7499 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R (R Z5330 u42 42) u90 90),Z1116,Z1116⟩,⟨Z2024,(R Z5842 u48 48),Z2024,Z2024⟩,⟨(R u126 Z3206 126),Z6612,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4803 u42 42),Z7818,(R u1 Z404 1)⟩,⟨Z1373,Z5449,Z1373,Z1373⟩,⟨(R u108 Z2284 108),(R Z6064 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3456,(R Z6796 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z5076 u84 84) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1602 u96 96),(R Z5570 u48 48),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2612 u116 116),Z6238,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3755,Z7016,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4371 u96 96),Z7278,(R u1 Z37 1)⟩,⟨Z943,(R (R Z5197 u38 38) u90 90),Z943,Z943⟩,⟨(R u108 Z1855 108),(R (R Z5715 u38 38) u42 42),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2954 121),(R Z6454 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4666 u48 48),(R Z7586 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5362 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2073 120),Z5960,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6664,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4834 u96 96) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5472 u42 42),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),Z6102,(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,⟨Z3524,(R Z6841 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5596 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z6296 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3818,(R (R Z7080 u16 16) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4439 u45 45) u96 96),(R (R Z7401 u16 16) u28 28),(R u65 Z70 65)⟩,⟨Z983,(R Z5241 u96 96),Z983,Z983⟩,⟨(R Z1923 u117 117),(R (R (R Z5764 u42 42) u45 45) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),Z6508,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4754 u84 84),Z7667,(R u71 Z325 71)⟩,⟨Z1193,(R (R Z5395 u45 45) u90 90),Z1193,Z1193⟩,⟨(R u108 Z2164 108),Z5994,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3333,Z6720,Z3333,Z3333⟩⟩,⟨⟨(R u107 Z523 107),(R Z4862 u42 42),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1485,(R (R Z5514 u48 48) u96 96),Z1485,Z1485⟩,⟨(R u107 Z2446 107),Z6148,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3589,Z6887,Z3589,Z3589⟩⟩,⟨⟨Z754,(R (R (R Z5119 u45 45) u84 84) u96 96),Z754,Z754⟩,⟨Z1744,(R (R (R Z5634 u48 48) u96 96) u117 117),Z1744,Z1744⟩,⟨(R Z2692 u56 56),(R Z6330 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3864,(R Z7156 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z161,Z4508,(R (R Z7448 u16 16) u28 28),Z161⟩,⟨(R Z1074 u117 117),(R Z5287 u45 45),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5788 u42 42),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6562 u28 28) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4776 u45 45),(R (R Z7746 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2241 107),Z6030,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3385,(R Z6764 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z578,Z4903,Z578,Z578⟩,⟨Z1568,(R Z5541 u38 38),Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6198,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z6906,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5140 u38 38) u45 45) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5661 u38 38),Z1764,Z1764⟩,⟨(R Z2848 u56 56),Z6366,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4138 u84 84) u96 96),Z7208,(R (R Z4138 u84 84) u96 96),(R (R Z4138 u84 84) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4170 u84 84),Z7216,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5149 u42 42) u45 45) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),(R Z5667 u42 42),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 Z2858 120),Z6378,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z166,(R Z4531 u38 38),(R (R Z7459 u16 16) u116 116),Z166⟩,⟨Z1082,(R (R Z5294 u48 48) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z5822 u45 45) u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u116 116),Z6574,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4788 u38 38) u90 90),(R (R Z7761 u28 28) u116 116),(R u71 Z366 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5431 u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6042 u16 16),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3424,(R Z6782 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z584,(R Z5061 u84 84),Z584,Z584⟩,⟨Z1578,(R (R Z5547 u42 42) u117 117),Z1578,Z1578⟩,⟨Z2576,Z6212,Z2576,Z2576⟩,⟨Z3661,Z6916,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4288 u48 48) u90 90),(R Z7248 u28 28),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5178 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨(R u120 (R Z2930 u116 116) 120),Z6422,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4635 u45 45) u117 117),(R Z7524 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R (R Z5342 u42 42) u90 90) u96 96),Z1125,Z1125⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5849 u48 48) u117 117),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6628,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4816 u42 42),Z7831,(R u65 Z424 65)⟩,⟨Z1381,(R (R Z5456 u38 38) u45 45),Z1381,Z1381⟩,⟨(R u108 Z2294 108),Z6076,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3500,Z6811,Z3500,Z3500⟩⟩,⟨⟨Z644,(R (R Z5083 u84 84) u90 90),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5577 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6254 u28 28),Z2632,Z2632⟩,⟨Z3776,Z7041,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4392 u45 45),Z7286,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5207 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R (R Z5731 u38 38) u45 45),Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6468,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4687,(R Z7592 u28 28),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5972 u16 16),Z2083,Z2083⟩,⟨Z3317,(R Z6682 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4841 u45 45),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5490 u48 48) u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2432 107),Z6114,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R Z6854 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z5103 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5609 u42 42) u45 45) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z6306 u16 16),Z2668,Z2668⟩,⟨Z3830,Z7107,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4462 u96 96),(R Z7416 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5260 u38 38) u45 45),Z1023,Z1023⟩,⟨Z1966,(R (R (R Z5770 u42 42) u48 48) u117 117),Z1966,Z1966⟩,⟨(R u121 Z3045 121),(R Z6528 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4760 u45 45) u84 84),(R Z7690 u28 28),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R (R Z5401 u48 48) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6004,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3352,Z6740,Z3352,Z3352⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4876 u45 45) u48 48),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1498,(R Z5520 u96 96),Z1498,Z1498⟩,⟨(R u108 Z2497 108),Z6166,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3610,Z6892,Z3610,Z3610⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5125 u84 84) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1752,(R Z5641 u96 96),Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6344 u16 16) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,(R Z7189 u16 16),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4184 u84 84),Z7227,(R u1 Z13 1)⟩,⟨Z873,(R (R (R Z5153 u42 42) u84 84) u117 117),Z873,Z873⟩,⟨(R u107 Z1796 107),(R (R Z5680 u45 45) u48 48),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2877 u117 117),Z6390,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4564 u42 42) u48 48),(R Z7469 u16 16),(R Z190 u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5302,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R (R Z5828 u45 45) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3195 126),Z6592,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4793 u90 90),Z7777,(R u71 Z370 71)⟩,⟨Z1361,(R Z5438 u96 96),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6050,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3430,(R Z6786 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R u108 Z588 108),(R Z5068 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1592,(R Z5560 u45 45),Z1592,Z1592⟩,⟨Z2593,Z6224,Z2593,Z2593⟩,⟨Z3690,(R Z6939 u16 16),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4308 u90 90),Z7267,(R u65 Z30 65)⟩,⟨Z917,(R Z5185 u84 84),Z917,Z917⟩,⟨Z1837,(R Z5703 u117 117),Z1837,Z1837⟩,⟨(R u57 Z2947 57),Z6440,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z286,(R Z4646 u45 45),Z7547,Z286⟩,⟨Z1129,(R (R Z5352 u38 38) u90 90),Z1129,Z1129⟩,⟨(R u120 Z2062 120),(R Z5858 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3254,Z6636,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R Z4822 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5463 u38 38),Z1388,Z1388⟩,⟨Z2339,Z6084,Z2339,Z2339⟩,⟨Z3506,(R Z6819 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z650 u78 78),(R Z5088 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6268,Z2652,Z2652⟩,⟨Z3789,(R Z7051 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4408 u117 117),(R Z7300 u16 16),(R u65 Z63 65)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨Z1898,(R (R Z5736 u38 38) u48 48),Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z6488 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4707,Z7613,(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5980,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),Z4847,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5498,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2437,Z6128,Z2437,Z2437⟩,⟨Z3566,Z6864,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R Z5109 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R (R Z5615 u42 42) u96 96),Z1712,Z1712⟩,⟨Z2675,(R Z6314 u16 16),Z2675,Z2675⟩,⟨Z3854,(R Z7130 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4476 u42 42),(R (R Z7434 u16 16) u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5271 u42 42),Z1049,Z1049⟩,⟨(R Z1975 u110 110),(R (R Z5775 u42 42) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3055 121),(R Z6538 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z334,(R (R Z4764 u84 84) u117 117),(R Z7716 u116 116),Z334⟩,⟨(R u57 Z1239 57),(R Z5411 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6012,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3359,Z6745,Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z4882 u45 45),Z548,Z548⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨Z2507,(R Z6176 u16 16),Z2507,Z2507⟩,⟨Z3615,Z6896,Z3615,Z3615⟩⟩,⟨⟨Z811,(R (R Z5131 u48 48) u84 84),Z811,Z811⟩,⟨Z1757,(R (R Z5649 u96 96) u117 117),Z1757,Z1757⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6352,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3918,(R Z7194 u16 16),Z3918,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4227 u48 48),Z7233,(R u1 Z17 1)⟩,⟨Z882,(R (R Z5166 u45 45) u84 84),Z882,Z882⟩,⟨(R u107 Z1808 107),(R Z5685 u45 45),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 Z2914 120),Z6398,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z194,(R (R Z4574 u42 42) u117 117),(R (R Z7486 u16 16) u116 116),Z194⟩,⟨Z1108,(R Z5321 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5838 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3201 126),Z6602,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4798 u90 90),(R Z7801 u116 116),(R u1 Z392 1)⟩,⟨Z1369,(R Z5444 u42 42),Z1369,Z1369⟩,⟨(R u108 Z2281 108),Z6058,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3445,Z6793,Z3445,Z3445⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z5073 u84 84) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1598,(R Z5566 u48 48),Z1598,Z1598⟩,⟨(R Z2608 u116 116),Z6232,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3752,(R Z6992 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4330 u42 42),Z7275,(R u65 Z34 65)⟩,⟨Z940,(R Z5193 u90 90),Z940,Z940⟩,⟨(R u108 Z1849 108),(R (R Z5711 u38 38) u42 42),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2951 121),Z6448,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4654 u48 48),(R Z7568 u28 28),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5357 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2070 120),Z5954,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3260,Z6650,Z3260,Z3260⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4830 u45 45) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1392,(R Z5468 u42 42),Z1392,Z1392⟩,⟨(R Z2346 u110 110),(R Z6096 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3517,Z6838,Z3517,Z3517⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z5092 u42 42) u84 84),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u1 Z1677 1),(R Z5592 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2658,(R Z6288 u116 116),Z2658,Z2658⟩,⟨Z3805,(R Z7075 u16 16),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4422 u96 96),(R Z7353 u28 28),(R u65 Z67 65)⟩,⟨Z977,(R Z5228 u48 48),Z977,Z977⟩,⟨(R Z1920 u117 117),(R (R (R Z5761 u42 42) u45 45) u48 48),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6500,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4751 u84 84),(R Z7632 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5391 u45 45) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5988,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,(R Z6716 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R Z519 u43 43),(R Z4857 u38 38),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1479,(R Z5509 u96 96),Z1479,Z1479⟩,⟨Z2441,Z6136,Z2441,Z2441⟩,⟨Z3572,Z6884,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R Z5114 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R (R Z5627 u45 45) u96 96),Z1739,Z1739⟩,⟨Z2682,(R Z6322 u16 16),Z2682,Z2682⟩,⟨Z3861,(R Z7150 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z158,Z4494,(R (R Z7445 u16 16) u28 28),Z158⟩,⟨Z1070,(R Z5276 u42 42),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z5781 u42 42),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z6552 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4769,(R (R Z7739 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R Z5421 u42 42),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2226 107),(R Z6024 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3380,Z6757,Z3380,Z3380⟩⟩,⟨⟨Z575,Z4892,Z575,Z575⟩,⟨Z1560,(R (R Z5535 u38 38) u48 48),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z6902 u16 16),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),(R Z5136 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R (R Z5656 u38 38) u48 48),Z1761,Z1761⟩,⟨Z2825,Z6360,Z2825,Z2825⟩,⟨(R Z4022 u48 48),Z7203,(R Z4022 u48 48),(R Z4022 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u90 90),Z7242,(R u65 Z21 65)⟩,⟨Z897,(R (R Z5172 u48 48) u84 84),Z897,Z897⟩,⟨Z1821,(R (R Z5689 u48 48) u117 117),Z1821,Z1821⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6410 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4624 u45 45) u48 48),Z7500,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5333 u48 48) u90 90),Z1119,Z1119⟩,⟨Z2030,(R (R Z5843 u48 48) u117 117),Z2030,Z2030⟩,⟨(R u126 Z3208 126),Z6618,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4809 u117 117),Z7820,(R u65 Z415 65)⟩,⟨Z1375,(R Z5450 u117 117),Z1375,Z1375⟩,⟨(R u108 Z2285 108),Z6066,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3488,(R Z6804 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5078 u42 42) u84 84) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1603 u96 96),(R Z5571 u48 48),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3756,Z7017,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4372 u96 96),Z7280,(R u1 Z38 1)⟩,⟨Z954,(R (R Z5198 u42 42) u90 90),Z954,Z954⟩,⟨Z1857,(R (R Z5716 u38 38) u42 42),Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R Z6456 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4667 u48 48),(R Z7588 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5363 u38 38) u42 42) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z5962,Z2074,Z2074⟩,⟨(R u126 Z3293 126),(R Z6666 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4836 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5481 u45 45) u48 48),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6106,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3527,(R Z6842 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5098 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5597 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),(R Z6298 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3821,Z7083,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4440 u45 45) u96 96),(R Z7404 u16 16),(R u65 Z71 65)⟩,⟨Z986,(R Z5250 u45 45),Z986,Z986⟩,⟨Z1951,(R (R Z5766 u42 42) u45 45),Z1951,Z1951⟩,⟨(R u57 Z3022 57),Z6512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4755 u84 84) u96 96),Z7668,(R u71 Z326 71)⟩,⟨Z1199,(R (R Z5396 u45 45) u90 90),Z1199,Z1199⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨Z3337,(R Z6721 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z525,(R Z4863 u42 42),Z525,Z525⟩,⟨Z1487,(R Z5515 u96 96),Z1487,Z1487⟩,⟨Z2451,Z6150,Z2451,Z2451⟩,⟨Z3591,Z6888,Z3591,Z3591⟩⟩,⟨⟨Z791,(R (R (R Z5120 u48 48) u84 84) u96 96),Z791,Z791⟩,⟨Z1746,(R (R Z5636 u48 48) u96 96),Z1746,Z1746⟩,⟨Z2735,(R Z6332 u16 16),Z2735,Z2735⟩,⟨Z3866,(R Z7161 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z162,Z4510,(R (R Z7450 u16 16) u28 28),Z162⟩,⟨(R Z1075 u117 117),(R (R Z5288 u45 45) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5817 u45 45) u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6564 u28 28) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4780 u117 117),(R Z7749 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5426,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6032,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3386,(R Z6769 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z5057 u84 84) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1569,(R (R Z5543 u42 42) u45 45),Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z6200,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z6907 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5141 u38 38) u48 48) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5662 u38 38),Z1765,Z1765⟩,⟨(R Z2849 u56 56),Z6368,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R (R Z4139 u84 84) u96 96),Z7209,(R (R Z4139 u84 84) u96 96),(R (R Z4139 u84 84) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4171 u84 84),(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R (R (R Z5150 u42 42) u48 48) u84 84),Z859,Z859⟩,⟨(R Z1790 u43 43),(R (R Z5668 u42 42) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 Z2859 120),Z6380,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z180,(R (R Z4539 u38 38) u117 117),(R Z7461 u16 16),Z180⟩,⟨Z1088,(R Z5296 u48 48),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5823 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6576,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4789 u42 42) u90 90),(R Z7762 u28 28),(R u71 Z367 71)⟩,⟨Z1341,(R (R Z5435 u45 45) u96 96),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6044 u16 16),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3425,(R (R Z6783 u16 16) u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z5063 u42 42) u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1579,(R Z5549 u42 42),Z1579,Z1579⟩,⟨(R (R Z2581 u54 54) u58 58),Z6214,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,(R Z6932 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4291 u90 90),(R Z7252 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1830,Z5697,Z1830,Z1830⟩,⟨(R u57 Z2939 57),Z6424,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R (R Z4636 u45 45) u117 117),(R (R Z7529 u28 28) u116 116),Z247⟩,⟨Z1126,(R (R (R Z5345 u48 48) u90 90) u96 96),Z1126,Z1126⟩,⟨Z2058,(R Z5852 u48 48),Z2058,Z2058⟩,⟨(R (R Z3233 u61 61) u64 64),Z6630,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4818 u45 45),(R Z7832 u116 116),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5457 u38 38) u48 48),Z1384,Z1384⟩,⟨Z2332,Z6078,Z2332,Z2332⟩,⟨Z3501,(R Z6816 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5580,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z6256 u28 28),Z2634,Z2634⟩,⟨Z3778,Z7042,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4396 u48 48),(R Z7292 u116 116),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5209 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5732 u38 38) u48 48),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2960 121),Z6472,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4691,(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2105 u42 42) u43 43) u45 45),Z5974,(R (R (R Z2105 u42 42) u43 43) u45 45),(R (R (R Z2105 u42 42) u43 43) u45 45)⟩,⟨Z3318,(R Z6684 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z493,(R Z4842 u48 48),Z493,Z493⟩,⟨Z1447,(R Z5492 u48 48),Z1447,Z1447⟩,⟨(R u107 Z2433 107),Z6118,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3550,Z6856,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5105 u42 42) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5610 u42 42) u48 48) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z6308 u16 16),Z2669,Z2669⟩,⟨Z3833,(R Z7116 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4464 u96 96),(R (R Z7421 u16 16) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5261 u38 38) u48 48),Z1032,Z1032⟩,⟨(R Z1971 u110 110),(R (R Z5772 u42 42) u48 48),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3046 121),Z6532,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4761 u48 48) u84 84),(R (R Z7695 u28 28) u116 116),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R (R Z5402 u48 48) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6006,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3353,Z6741,Z3353,Z3353⟩⟩,⟨⟨(R u107 Z538 107),(R Z4877 u45 45),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1499,(R Z5522 u42 42),Z1499,Z1499⟩,⟨(R u108 Z2498 108),Z6168,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3611,Z6893,Z3611,Z3611⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5126 u84 84) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1754,(R Z5642 u96 96),Z1754,Z1754⟩,⟨(R Z2745 u61 61),(R Z6346 u16 16),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3882,(R Z7190 u16 16),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4200,(R Z7228 u28 28),(R u1 Z14 1)⟩,⟨Z875,(R (R Z5155 u42 42) u84 84),Z875,Z875⟩,⟨Z1797,(R Z5681 u45 45),Z1797,Z1797⟩,⟨(R u120 Z2908 120),Z6392,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4566 u42 42),(R (R Z7472 u16 16) u116 116),(R Z191 u84 84)⟩,⟨Z1103,(R (R Z5314 u90 90) u96 96),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5831 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),(R Z6594 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z386,(R Z4794 u90 90),(R Z7780 u116 116),Z386⟩,⟨(R Z1363 u28 28),(R (R Z5439 u96 96) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6052,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3437,(R Z6787 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z589,(R (R Z5069 u84 84) u117 117),Z589,Z589⟩,⟨Z1594,(R Z5561 u45 45),Z1594,Z1594⟩,⟨Z2596,(R Z6226 u116 116),Z2596,Z2596⟩,⟨Z3691,(R (R Z6944 u16 16) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4316,Z7271,(R u65 Z31 65)⟩,⟨Z926,(R Z5186 u84 84),Z926,Z926⟩,⟨Z1845,Z5707,Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6442 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z289,(R Z4648 u45 45),Z7551,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5353 u42 42) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),(R Z5859 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3257,Z6644,Z3257,Z3257⟩⟩,⟨⟨Z436,Z4825,Z436,Z436⟩,⟨Z1389,(R (R Z5465 u42 42) u45 45),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6090,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3509,(R Z6829 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z651,(R (R Z5089 u84 84) u96 96),Z651,Z651⟩,⟨(R u1 Z1666 1),(R (R Z5588 u42 42) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6272,Z2655,Z2655⟩,⟨Z3799,(R Z7068 u16 16),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4415,(R (R Z7305 u16 16) u116 116),(R u65 Z64 65)⟩,⟨Z973,Z5223,Z973,Z973⟩,⟨Z1899,(R (R Z5737 u38 38) u48 48),Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6492,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4715 u117 117),(R Z7616 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5380 u42 42) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5982,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z6710 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z516 u43 43),Z4848,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5502,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z6130 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,(R Z6867 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R Z5110 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1715,(R (R Z5616 u42 42) u96 96),Z1715,Z1715⟩,⟨Z2676,(R Z6316 u16 16),Z2676,Z2676⟩,⟨Z3858,(R Z7132 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4484 u45 45),(R Z7437 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5272 u42 42),Z1051,Z1051⟩,⟨(R Z1976 u110 110),(R Z5777 u42 42),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6542 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4766 u84 84),Z7717,(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6018,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3372,(R Z6746 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4887 u48 48),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1554,Z5530,Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6180,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z6898,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z814 1),(R Z5132 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5652 u96 96),Z1758,Z1758⟩,⟨(R u126 Z2815 126),Z6354,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3985 u90 90),(R Z7195 u16 16),(R Z3985 u90 90),(R Z3985 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u117 117),Z7237,(R u1 Z18 1)⟩,⟨Z884,(R (R Z5167 u45 45) u84 84),Z884,Z884⟩,⟨Z1814,(R Z5686 u45 45),Z1814,Z1814⟩,⟨(R u120 Z2920 120),Z6400,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4582 u42 42),Z7490,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R Z5323 u90 90) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R (R Z5839 u48 48) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z6604,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4799,Z7802,(R u1 Z396 1)⟩,⟨Z1370,(R Z5447 u48 48),Z1370,Z1370⟩,⟨(R u108 Z2282 108),Z6060,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3446,Z6794,Z3446,Z3446⟩⟩,⟨⟨Z593,(R (R Z5074 u84 84) u90 90),Z593,Z593⟩,⟨(R Z1600 u96 96),(R Z5567 u48 48),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2610 u116 116),(R Z6234 u16 16),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3753,(R Z6994 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z35,(R Z4340 u45 45),(R Z7276 u116 116),Z35⟩,⟨Z941,(R (R Z5195 u90 90) u96 96),Z941,Z941⟩,⟨Z1851,(R (R Z5712 u38 38) u42 42),Z1851,Z1851⟩,⟨(R u121 Z2952 121),Z6450,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,(R Z4655 u48 48),(R Z7578 u28 28),Z296⟩,⟨(R u7 Z1141 7),(R Z5358 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z5956,Z2071,Z2071⟩,⟨Z3263,Z6652,Z3263,Z3263⟩⟩,⟨⟨Z470,(R (R Z4831 u48 48) u96 96),Z470,Z470⟩,⟨Z1393,(R (R Z5469 u42 42) u117 117),Z1393,Z1393⟩,⟨Z2347,Z6098,Z2347,Z2347⟩,⟨Z3519,(R Z6839 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5094 u45 45) u84 84),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u1 Z1678 1),(R Z5593 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2659,Z6292,Z2659,Z2659⟩,⟨Z3806,(R Z7076 u16 16),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4427 u38 38) u96 96),(R (R Z7360 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z980,Z5234,Z980,Z980⟩,⟨(R Z1921 u117 117),(R (R Z5762 u42 42) u45 45),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3018,Z6504,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4752 u84 84) u90 90),(R Z7645 u28 28),(R u71 Z322 71)⟩,⟨Z1177,(R (R Z5392 u45 45) u90 90),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5990 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,Z6717,Z3327,Z3327⟩⟩,⟨⟨Z520,(R (R Z4860 u42 42) u45 45),Z520,Z520⟩,⟨Z1481,(R (R Z5511 u42 42) u96 96),Z1481,Z1481⟩,⟨Z2443,Z6138,Z2443,Z2443⟩,⟨Z3575,Z6885,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5115 u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5631 u45 45) u96 96),Z1741,Z1741⟩,⟨Z2686,(R Z6324 u16 16),Z2686,Z2686⟩,⟨Z3862,Z7153,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z159,(R Z4498 u117 117),(R (R Z7446 u16 16) u28 28),Z159⟩,⟨(R Z1072 u117 117),(R (R Z5285 u45 45) u48 48),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5784 u42 42) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6558 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4771 u96 96),(R Z7740 u28 28),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5423 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2232 107),Z6026,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3382,Z6759,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z576 108),Z4893,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1563,(R Z5537 u38 38),Z1563,Z1563⟩,⟨(R u121 Z2535 121),(R Z6194 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z6903,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),(R Z5137 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,(R Z5657 u38 38),Z1762,Z1762⟩,⟨Z2836,(R Z6362 u28 28),Z2836,Z2836⟩,⟨(R Z4131 u84 84),Z7204,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4274 u42 42) u90 90),Z7243,(R u65 Z22 65)⟩,⟨Z909,(R (R Z5173 u48 48) u84 84),Z909,Z909⟩,⟨Z1822,(R Z5691 u48 48),Z1822,Z1822⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z6412 u28 28),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4627 u45 45),(R Z7512 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5334 u90 90),Z1121,Z1121⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5845 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6620,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4812,Z7822,(R u65 Z418 65)⟩,⟨Z1376,Z5452,Z1376,Z1376⟩,⟨(R u108 Z2286 108),Z6068,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3489,Z6805,Z3489,Z3489⟩⟩,⟨⟨Z637,(R (R (R Z5080 u45 45) u84 84) u90 90),Z637,Z637⟩,⟨(R Z1604 u96 96),(R Z5573 u117 117),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2619,Z6244,Z2619,Z2619⟩,⟨Z3757,Z7021,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4374,(R Z7281 u116 116),(R u1 Z39 1)⟩,⟨Z958,(R (R Z5200 u45 45) u90 90),Z958,Z958⟩,⟨(R u108 Z1859 108),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2956 121),Z6460,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4671 u48 48),(R Z7589 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2075 120),Z5964,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6668 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4837 u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5483 u45 45),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2427 u43 43) u45 45),Z6108,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3534,(R Z6843 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z5100 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5598 u38 38) u42 42) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),(R Z6300 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3823,Z7084,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4443 u48 48) u96 96),(R (R Z7409 u16 16) u116 116),Z87⟩,⟨Z989,(R Z5251 u48 48),Z989,Z989⟩,⟨Z1954,(R (R Z5767 u42 42) u45 45),Z1954,Z1954⟩,⟨(R u57 Z3029 57),Z6516,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4756 u84 84),Z7672,(R u71 Z327 71)⟩,⟨Z1203,(R (R Z5397 u48 48) u90 90),Z1203,Z1203⟩,⟨(R u108 Z2177 108),Z5998,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3339,(R Z6733 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4864 u42 42) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1495,(R Z5516 u96 96),Z1495,Z1495⟩,⟨(R u108 Z2485 108),Z6152,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3593,Z6889,Z3593,Z3593⟩⟩,⟨⟨Z802,(R (R Z5121 u84 84) u96 96),Z802,Z802⟩,⟨Z1749,(R (R Z5637 u48 48) u96 96),Z1749,Z1749⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6338 u16 16),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,(R Z7165 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4516 u38 38) u42 42),(R (R (R Z7451 u16 16) u28 28) u116 116),Z163⟩,⟨Z1076,(R Z5291 u45 45),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5818 u45 45) u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6568 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4782,(R (R Z7752 u28 28) u116 116),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z5427 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6034,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3388,(R Z6779 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z580,(R Z5058 u84 84),Z580,Z580⟩,⟨Z1571,(R (R Z5544 u42 42) u48 48),Z1571,Z1571⟩,⟨(R u121 Z2548 121),Z6202,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z6910,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5142 u38 38) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R (R Z5664 u42 42) u45 45),Z1768,Z1768⟩,⟨(R Z2850 u56 56),Z6370,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4142 u84 84),Z7210,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42093 ok42093)
