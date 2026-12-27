import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38797 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105562176487448) (lf 882806693175001126) (lf 155653)) (node (lf 8486322024707295297670) (lf 1035927976698888232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738445) (lf 126450682888250) (lf 14832738445) (lf 14832738445)) (node (lf 1974449) (lf 1130522265135022122) (lf 1974449) (lf 1974449))) (node (node (lf 79791760605864921497911300) (lf 15033524320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 94565114003500) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068439) (lf 1008923970718318664) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884563640414) (lf 7010429355525432049672) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46731190542357) (lf 3892641816) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 12885639232) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418639) (lf 1144040757645852762) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408169) (lf 7010429357724455305228) (lf 3408169) (lf 3408169))) (node (node (lf 6375596055) (lf 1008892084880736284) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 15435907174) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781927) (lf 1130534358286712852) (lf 16577781927) (lf 16577781927)) (node (lf 3277151) (lf 8191327227616722354196) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138823) (lf 94560953106443) (lf 7969885246033140170794) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 125351037042728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1966304) (lf 126450951569466) (lf 1966304) (lf 1966304)) (node (lf 2056403) (lf 134703329247300) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 1144014369366392843) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 8265060173910305767468) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106505241) (lf 125351439925320) (lf 48934106505241) (lf 48934106505241)) (node (lf 3318163) (lf 828747002958528520) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 13690830872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216672799) (lf 16107044936) (lf 69823216672799) (lf 69823216672799)) (node (lf 23623114846) (lf 1103473177297993736) (lf 23623114846) (lf 23623114846)) (node (lf 3424567) (lf 828753600296828940) (lf 3424567) (lf 3424567))) (node (node (lf 12886196380) (lf 10469851164) (lf 12886196380) (lf 12886196380)) (node (lf 98530627489893313900199942) (lf 100062672142390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098570) (lf 1103503964563554326) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408231) (lf 7305703369191469744150) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 891820490707484740) (lf 1409392645)) (node (lf 97318390292621) (lf 7114276904) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 1116998268757803072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 1103500669115629636) (lf 8523800631) (lf 8523800631))) (node (node (lf 385041) (lf 1008918475777507404) (lf 385041) (lf 385041)) (node (lf 11437512784544503578646) (lf 9372062976718496792620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762043093) (lf 9150548947436481200212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 828755799051681800) (lf 3293453) (lf 3293453))) (node (node (lf 1261056275853246472) (lf 116553870163992) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1144019320927797406) (lf 125358553464916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504023779) (lf 1130525561388253192) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7305586274501646270484) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 1035913683316555804) (lf 11476983971) (lf 11476983971)) (node (lf 12101460469257547055112) (lf 1026920777310076982) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826572574799) (lf 1130494776941264932) (lf 69826572574799) (lf 69826572574799)) (node (lf 3441009) (lf 6272631660065350516762) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 475147) (lf 8191327255104513048646) (lf 1105927)) (node (lf 7449485359) (lf 117659287601196) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1080969471202246720) (lf 52232775721031) (lf 52232775721031)) (node (lf 25233924214) (lf 1103512765085892696) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473609) (lf 1026943869403299936) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 589882) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1144031961552732246) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 7305793433487435923464) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 1008922871206674456) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 15435874394) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 1130525561656688652) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 7969759133148945661972) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 589864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341934) (lf 1130507971215212582) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3187075) (lf 7305703376888051138596) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 117656804573208) (lf 999900283486847014) (lf 155659)) (node (lf 26940786647049) (lf 4832313384) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 963886874261880890) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 1130507971886301232) (lf 811059) (lf 811059))) (node (node (lf 9195012228) (lf 868363) (lf 9195012228) (lf 9195012228)) (node (lf 26941055115281) (lf 7896071249239915102252) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076770979996205891734) (lf 1144031961552699464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203773386943) (lf 8191020976244990836744) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670533) (lf 131948911853592) (lf 117108525670533) (lf 117108525670533)) (node (lf 483357) (lf 12885770304) (lf 483357) (lf 483357)) (node (lf 105785658223678075989245982) (lf 1144050653250650202) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 7969660049559096819724) (lf 3162411) (lf 3162411))) (node (node (lf 1564831) (lf 7527046286976412385308) (lf 1564831) (lf 1564831)) (node (lf 117111747289221) (lf 16643981418) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 1130496975025029142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 828752501456273430) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204363) (lf 100064618266664) (lf 972878686393663536) (lf 1204363)) (node (lf 94569476931722) (lf 1026932871938015272) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 136347495776314) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 134704671424600) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 126452897726522) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880044) (lf 9150548925446248644652) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287332377) (lf 1144040757645852744) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 15033171992) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251522628260181950494) (lf 117661435084876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321437) (lf 1130500272620437512) (lf 15101321437) (lf 15101321437)) (node (lf 3211583) (lf 7969759128750899150860) (lf 3211583) (lf 3211583))) (node (node (lf 15033958556) (lf 7084369465202851627036) (lf 15033958556) (lf 15033958556)) (node (lf 98531217821735768159698950) (lf 7822284278442500816950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164155175485482) (lf 1130494776270176282) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359083) (lf 891813891356016662) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 94567060275244) (lf 999907981276201030) (lf 4630683653)) (node (lf 130304007577765) (lf 126450951569448) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785989) (lf 8265096213702441074752) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114800375) (lf 1130534361507938372) (lf 17114800375) (lf 17114800375))) (node (node (lf 385055) (lf 117656804606038) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 112162400469046) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687700) (lf 8855446078252865290324) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260687) (lf 7231916385199915925512) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 139646432919576) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 136353669906516) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1130485979237498892) (lf 15504007331) (lf 15504007331)) (node (lf 3424585) (lf 6272631656766815633428) (lf 3424585) (lf 3424585))) (node (node (lf 15235113123) (lf 864785690750451752) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1144014369366540342) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324303) (lf 138001058660388) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359091) (lf 6272640672762163413028) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1105992) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 9372062987713613070400) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130745) (lf 6051162634893771505672) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 1144037459715145824) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 737338) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 9150593984532266614870) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 7969885227341442498568) (lf 3277083) (lf 3277083))) (node (node (lf 14832345243) (lf 1117009263874179096) (lf 14832345243) (lf 14832345243)) (node (lf 14161633475) (lf 17046683738) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 1103472078591655956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7969786154746709934100) (lf 3490133) (lf 3490133))) (node (node (lf 56628540153895) (lf 737320) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495237412451287052) (lf 963875879145439290) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139654017630382) (lf 1130514568285077542) (lf 139654017630382) (lf 139654017630382)) (node (lf 3383707) (lf 891813892295540772) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 126452897726488) (lf 7969885243834116915238) (lf 548883)) (node (lf 1333091880732491784) (lf 136347495383080) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989319) (lf 1144031961552699450) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1130512369932877872) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 62126769446953) (lf 864785693569187884) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 7114276936) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555359906676926) (lf 6272568599774962565128) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 116558232961156) (lf 116558232961156)) (node (lf 1423172670513840156) (lf 13690830920) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 139653010940118) (lf 1130480481410842632) (lf 139653010940118) (lf 139653010940118)) (node (lf 3309867) (lf 6272568601973985820684) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 10469572636) (lf 14966579355) (lf 14966579355)) (node (lf 954875284410613892) (lf 139654620758136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081637) (lf 1130507970141470742) (lf 16712081637) (lf 16712081637)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 117656804573224) (lf 7969885249331675054128) (lf 1597587)) (node (lf 3288703019) (lf 1008922871206674472) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 918839882200711232) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 1130511271360757822) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 954868683179196480) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 94565114265644) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 8855392030659290234956) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 828753600028393480) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 16107044888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200686117039) (lf 126457528238156) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305049) (lf 1103489669972656136) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 85766739279900) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 8486367065097252634678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676941) (lf 1130507970409906202) (lf 15906676941) (lf 15906676941)) (node (lf 3506539) (lf 1071957876451164182) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074084997) (lf 1026915279751708683) (lf 7969876249829001691198) (lf 11074084997)) (node (lf 1062946280693907620) (lf 139646433312808) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 105560230543424) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 1130525565549002822) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 1080981567373705302) (lf 1302667) (lf 1302667)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 8855473099850629562452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 882806691161735176) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 116553870278680) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115624272048) (lf 125358687682646) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848542244) (lf 1130496974353940492) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195211) (lf 6494001592850987663380) (lf 3195211) (lf 3195211))) (node (node (lf 55528357437477) (lf 1008900880973791272) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 8265105215404137693238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 1103503965503078436) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 13691347020) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 139649520484396) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 116554273030216) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056429) (lf 7231754255613330292744) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 1144040757645852683) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 868410) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034767) (lf 9371981935014948159574) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 8781623031379431981064) (lf 3227941) (lf 3227941))) (node (node (lf 14832345229) (lf 1117010363385823256) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 131956428636256) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 1130500273425743892) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178841) (lf 999900282278887444) (lf 3178841) (lf 3178841))) (node (node (lf 88859811120685952352403462) (lf 868392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480331) (lf 1116998268757737530) (lf 15906480331) (lf 15906480331)) (node (lf 202317723713584) (lf 1130534359494672422) (lf 202317723713584) (lf 202317723713584)) (node (lf 3506559) (lf 8781623046772594769956) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 7453277332776530870314) (lf 1138821)) (node (lf 58827831861283) (lf 1035933474257109032) (lf 58827831861283) (lf 58827831861283)) (node (lf 16107962572) (lf 139646433181754) (lf 16107962572) (lf 16107962572)) (node (lf 2023651) (lf 1103503966308384816) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 100064886734902) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 94565114118188) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348809) (lf 123152416637000) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 7231799291609604079624) (lf 3227907) (lf 3227907))) (node (node (lf 30238650343447) (lf 12214255640) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956087) (lf 15033172040) (lf 69823350956087) (lf 69823350956087)) (node (lf 139652943757470) (lf 1130485978969063432) (lf 139652943757470) (lf 139652943757470)) (node (lf 3211569) (lf 7969669056758351577100) (lf 3211569) (lf 3211569))) (node (node (lf 12953313437) (lf 10469720092) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 963870381587251254) (lf 1630279) (lf 1630279)) (node (lf 16644882660) (lf 1130512368188047382) (lf 16644882660) (lf 16644882660)) (node (lf 3457381) (lf 6494019608349008805910) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 9060565032) (lf 882809992917844030) (lf 872488965)) (node (lf 3288703013) (lf 117653784674344) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 1026926274868215872) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 1130522266477199422) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828891447050372) (lf 9328869448) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638307680295) (lf 1116987273641803820) (lf 34638307680295) (lf 34638307680295)) (node (lf 103971162662587912732344344) (lf 963886874530332756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178765) (lf 7969741112153366380552) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 918834384642424856) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144030826654) (lf 139651667968076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1130514566271811592) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 6493929535256949604372) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 7896161312436369653788) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 918834384642572342) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 1130522264061280282) (lf 62129856929895) (lf 62129856929895)) (node (lf 3309935) (lf 7969885235038023893014) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 1144008872412823596) (lf 8781541999571487998020) (lf 13221601413)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 8855464081656258527296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 9329000538) (lf 1433759) (lf 1433759)) (node (lf 135802505322663) (lf 131953610063926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224209946) (lf 9372026969911710318676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 999900281473581064) (lf 3227927) (lf 3227927))) (node (node (lf 86871888846986) (lf 131948912115736) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033746499) (lf 136353804124246) (lf 5033746499) (lf 5033746499)) (node (lf 15369789605) (lf 1130512367516958732) (lf 15369789605) (lf 15369789605)) (node (lf 3375437) (lf 7969741118750436147220) (lf 3375437) (lf 3375437))) (node (node (lf 125905692565667) (lf 1144008871808172072) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 9150593966940080570422) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192058031) (lf 1103478676869480486) (lf 132507192058031) (lf 132507192058031)) (node (lf 3449251) (lf 7969759141945038684196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 14362402902) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226795) (lf 963864884029112364) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415255) (lf 1080980466318344264) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 6124985639985762959368) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 954848888546885656) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 12885491776) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701855) (lf 1117015860944044122) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 123152416636952) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 15301689444) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 1130512368053829652) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 7969876226739257507860) (lf 3440987) (lf 3440987))) (node (node (lf 819750800901554310) (lf 100059450884136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 117653516124218) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194289) (lf 1130511270018580522) (lf 16175194289) (lf 16175194289)) (node (lf 94567060045848) (lf 828759099599880230) (lf 94567060045848) (lf 94567060045848)))))) (node (node (node (node (node (lf 286725) (lf 9060286488) (lf 891813892429758502) (lf 286725)) (node (lf 26940786663461) (lf 100062672109608) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480269) (lf 7114129466) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947))) (node (node (lf 79791760605869320014209030) (lf 15301640203) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8781505959783715651750) (lf 1080958476085575724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571270) (lf 1026938369496236104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563640382) (lf 7231790284410349322248) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10182728842672787832836) (lf 105557411561496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584834533905444192282) (lf 123158187999296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105784551419033653416149022) (lf 131948912394330) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424553) (lf 7231790286609372577804) (lf 3424553) (lf 3424553))) (node (node (lf 6375858207) (lf 1116978477548240924) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 15503777959) (lf 1130488178931875862) (lf 15503777959) (lf 15503777959)) (node (lf 3293535) (lf 7969687076654419230742) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1204359) (lf 94567328481320) (lf 855785096081817648) (lf 1204359)) (node (lf 783720904639398026) (lf 7114129448) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1080990361923141690) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 134703463465030) (lf 2056371) (lf 2056371))) (node (node (lf 24740152582149) (lf 9060433978) (lf 24740152582149) (lf 24740152582149)) (node (lf 132504104607917) (lf 8265096202707324796972) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 1117018059967332424) (lf 66526426882073) (lf 66526426882073)) (node (lf 3449251) (lf 7305604282303086018568) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546404981246148614) (lf 14227767320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 96111964126363120197550110) (lf 16643981384) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818520) (lf 1130494775062216712) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522871) (lf 7305658327697637818380) (lf 3522871) (lf 3522871))) (node (node (lf 15033680028) (lf 131951865233436) (lf 15033680028) (lf 15033680028)) (node (lf 98531217785703672605851654) (lf 1116992771199549494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 1130525562327777302) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424615) (lf 7969786155846221561878) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483134469) (lf 94561892663303) (lf 972885284000301124) (lf 2483134469)) (node (lf 95119232770189) (lf 131948912263208) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 1144019866924679232) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 1130522266879852612) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 1008922873824018516) (lf 647185) (lf 647185)) (node (lf 105015777091763) (lf 12214288438) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930391) (lf 1117009263874228308) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 7969759126551875895304) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 6040272920) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 126458065109076) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130534357481406472) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7969669061156398088212) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 11543085096) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061188665352) (lf 1035927976699035702) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 69826438324327) (lf 1130496975964553252) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457393) (lf 6493992588950267789338) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 1138746) (lf 8781623065464292442182) (lf 73735)) (node (lf 3154468903) (lf 11543461932) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1116998268758081600) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 1130534362850115672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 1035951068658057312) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 13690830906) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 8412724221582542372950) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 7969876220142187741192) (lf 3162395) (lf 3162395))) (node (node (lf 1946378261) (lf 1026937269984591896) (lf 1946378261) (lf 1946378261)) (node (lf 13624729795) (lf 868442) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1130534357749841932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391829) (lf 828759098391920660) (lf 3391829) (lf 3391829))) (node (node (lf 125355399856260) (lf 13690830888) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 9372062982216054931510) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235950) (lf 1130511269750145062) (lf 131957436235950) (lf 131957436235950)) (node (lf 3219847) (lf 7969786163542802956324) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 9328869400) (lf 1071957877524906022) (lf 286731)) (node (lf 1333091880732508196) (lf 6040272936) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 1008922871206674490) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 1103489672657010736) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9195012228) (lf 1138794) (lf 9195012228) (lf 9195012228)) (node (lf 62125695672361) (lf 864785692495446060) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 123151745499208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443678942) (lf 5682272789415183171592) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 85771907383428) (lf 11543085080) (lf 85771907383428) (lf 85771907383428)) (node (lf 532525) (lf 131954281152576) (lf 532525) (lf 532525)) (node (lf 140202833862871) (lf 9371972933313251541088) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195179) (lf 8191020978444014092300) (lf 3195179) (lf 3195179))) (node (node (lf 1826975) (lf 100066027552796) (lf 1826975) (lf 1826975)) (node (lf 125907840311429) (lf 17046683754) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175128805) (lf 1130500273559961622) (lf 16175128805) (lf 16175128805)) (node (lf 3408225) (lf 7305649325995941199894) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335435) (lf 9060286504) (lf 7305766433879904206896) (lf 1335435)) (node (lf 95668988559498) (lf 1080976068271767592) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 139646433312826) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 138003206307928) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 139647037456442) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685166) (lf 9371909854331165917228) (lf 131954281685166) (lf 131954281685166)) (node (lf 66526426865737) (lf 131948912394312) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 118209782210711) (lf 15301640216) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372719) (lf 13690945612) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321433) (lf 134702523547656) (lf 15101321433) (lf 15101321433)) (node (lf 3244351) (lf 828759097855049740) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 7896071254737473241142) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177957) (lf 1130496975293464602) (lf 16175177957) (lf 16175177957)) (node (lf 3391851) (lf 909828289865531414) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 954857688062918700) (lf 1071965575314260038) (lf 4630814725)) (node (lf 130304007577741) (lf 1080990361923141672) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 9150539929242110165056) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 1130514570432561222) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 1008923973335646294) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006221012) (lf 9150593983432754987092) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293455) (lf 7305703361494888349704) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 963875879145439256) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575609) (lf 139652204838996) (lf 12953575609) (lf 12953575609)) (node (lf 1035953273856082082) (lf 1130488178260787212) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 6493992585651732906004) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 94562832187432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 9371864823832450269238) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 1130507971080994852) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391859) (lf 828753601907441700) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 589835) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 11543593004) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 112156226453576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16711884985) (lf 6272523563778688778248) (lf 16711884985) (lf 16711884985))) (node (node (lf 10134659219) (lf 125351439925259) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 15033172026) (lf 12886417590) (lf 12886417590)) (node (lf 1008927826794610844) (lf 9371954913417183887446) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3293467) (lf 8191246156226359771144) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 1144030862041055256) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 125359358771296) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 1130493676355878932) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359063) (lf 882806691967041556) (lf 3359063) (lf 3359063))) (node (node (lf 88858040197222780681601030) (lf 15033172008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 182524098150412) (lf 105559156588602) (lf 182524098150412) (lf 182524098150412)) (node (lf 1974385) (lf 1103500667102363686) (lf 1974385) (lf 1974385)) (node (lf 3408255) (lf 972878685588357156) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 131950455947288) (lf 8191327237512327004198) (lf 548899)) (node (lf 1400875) (lf 139646432919592) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 123151745499194) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1130514568956166192) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 17046683655) (lf 221195) (lf 221195)) (node (lf 62125695639569) (lf 9371810775139363586092) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106603593) (lf 136347495645256) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 6493929528659879837704) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 1080958476085461016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 14227767368) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 1103463281693196296) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326251) (lf 6493929530858903093260) (lf 3326251) (lf 3326251))) (node (node (lf 12819095703) (lf 112160655638556) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 864791188308705334) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355549855972) (lf 1103489670912180246) (lf 136355549855972) (lf 136355549855972)) (node (lf 3375461) (lf 7969741119849947774998) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 9060433960) (lf 8191246178216592326704) (lf 1597603)) (node (lf 26941055131661) (lf 1026937269984591912) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 954868679756546112) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 1130512370872401982) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 963875882433953856) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 1116987273641672748) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 9150539935839179931724) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 7010510420318724866056) (lf 3260681) (lf 3260681))) (node (node (lf 963870386419851398) (lf 16643981336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140200686117023) (lf 13691076684) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305049) (lf 1130511267736879112) (lf 15101305049) (lf 15101305049)) (node (lf 3440961) (lf 7969885229540465754124) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 954848888547131420) (lf 3422871587) (lf 3422871587)) (node (lf 126458200121478) (lf 864791191127326774) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676909) (lf 1130511268944838682) (lf 15906676909) (lf 15906676909)) (node (lf 3539307) (lf 7969849206241004863510) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221568645) (lf 94565113888779) (lf 7969885257028256448574) (lf 13221568645)) (node (lf 1062946280693907596) (lf 1144046255204073512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 1144019866924826688) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 1130534361642156102) (lf 17114783959) (lf 17114783959))) (node (node (lf 1433739) (lf 1117010364392734806) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 125356540198966) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 9371981933915436531796) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 891813890416492552) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 117653516124184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 126458199326806) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1130500272888872972) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 828753600833699860) (lf 3244363) (lf 3244363))) (node (node (lf 10773096719422698307588) (lf 1035922479140667432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291179273090748661770) (lf 9371909859828724056118) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 1130525563267301412) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3375481) (lf 828755800930730020) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 14228185172) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 7896026213243641315372) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 1008922871206674504) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056413) (lf 7305541231908302716936) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 10469212184) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 16107044922) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 9372062999808240975958) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 1144031961552699416) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505183301) (lf 136354475212896) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911075) (lf 1130507970007253012) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 7969849205141493235732) (lf 3277145) (lf 3277145))) (node (node (lf 127005338427555) (lf 16107044904) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980237) (lf 1144019866924613690) (lf 13758980237) (lf 13758980237)) (node (lf 24696987696) (lf 1130500274902138922) (lf 24696987696) (lf 24696987696)) (node (lf 3539327) (lf 828755801064947750) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 7969786166841337839658) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1144019866924613672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1835212) (lf 1035951066443415610) (lf 1835212) (lf 1835212)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 864791188308672523) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 1080958476085690412) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 1080987063388209224) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 7305586267904576503816) (lf 3252619) (lf 3252619))) (node (node (lf 47830836387863) (lf 475160) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956063) (lf 15301640264) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 6051225687487578062860) (lf 3244337) (lf 3244337))) (node (node (lf 15100797085) (lf 123155772080156) (lf 15100797085) (lf 15100797085)) (node (lf 56629748359235) (lf 100061598400566) (lf 56629748359235) (lf 56629748359235)) (node (lf 16644964582) (lf 1130514567211335702) (lf 16644964582) (lf 16644964582)) (node (lf 3506533) (lf 828755799991205910) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 9329000488) (lf 891817192172601406) (lf 1409359877)) (node (lf 26941055082509) (lf 1008923970718318632) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1035933474257174592) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1130525565012131902) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828892453707914) (lf 123154362794056) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638307581975) (lf 1144008871808679980) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 8265105231896812109908) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195149) (lf 8191102041038283653128) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 954863182198259736) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287656622) (lf 117661971955796) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6913040483) (lf 1103500665089097736) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 828744804740546580) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 954848888949997596) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 954863182198407222) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 1130525562596212762) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342703) (lf 7969903249436533407766) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 1144008872681259052) (lf 8191327254005001420868) (lf 11074183301)) (node (lf 3288719403) (lf 11543314476) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1035933474525855808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 1130534361910591562) (lf 16577650871) (lf 16577650871))) (node (node (lf 95668115947654) (lf 139646433181703) (lf 95668115947654) (lf 95668115947654)) (node (lf 135802505322647) (lf 136351656640566) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 1026938369496268886) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 1071957875511640072) (lf 3277079) (lf 3277079))) (node (node (lf 85772310036618) (lf 136347495497752) (lf 85772310036618) (lf 85772310036618)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1130514566540247052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391821) (lf 8781397857995132813332) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565637) (lf 12214255656) (lf 125905692565637) (lf 125905692565637)) (node (lf 13691871370) (lf 9371954895824997842998) (lf 13691871370) (lf 13691871370)) (node (lf 140203907735727) (lf 1130500274633703462) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473785) (lf 8781415881189735350308) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134926082057) (lf 14362001419) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452267) (lf 94564040261676) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 1117009263874179144) (lf 122609976631495) (lf 122609976631495)) (node (lf 137455329968348) (lf 6272559592575707807752) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14161240211) (lf 963856087935844376) (lf 14161240211) (lf 14161240211)) (node (lf 3959775259) (lf 112163071557696) (lf 3959775259) (lf 3959775259)) (node (lf 69825364451415) (lf 1144039658134208602) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1144037459110920216) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 131956697071716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 1130514567077117972) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 8781532965983954173972) (lf 3473755) (lf 3473755))) (node (node (lf 1035923583015338118) (lf 864791188308672552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738501) (lf 6040387642) (lf 14832738501) (lf 14832738501)) (node (lf 16175194289) (lf 1130512369530224682) (lf 16175194289) (lf 16175194289)) (node (lf 1105944) (lf 7305703377987562766374) (lf 1105944) (lf 1105944)))))) (node (node (node (node (node (lf 548869) (lf 9328721944) (lf 909828290939273254) (lf 548869)) (node (lf 22542605918217) (lf 1144014369366392872) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 136347495497786) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931))) (node (node (lf 9195012228) (lf 15301959780) (lf 9195012228) (lf 9195012228)) (node (lf 1450033) (lf 1144008871808286764) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 117654858416200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563509310) (lf 7305577260705321746440) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 83418980732527781374738436) (lf 4832165912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532539) (lf 125357211287616) (lf 532539) (lf 532539)) (node (lf 105785658228184424664121374) (lf 139646433312858) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 7305577262904345001996) (lf 3457321) (lf 3457321))) (node (node (lf 1302683) (lf 1144000075715117084) (lf 1302683) (lf 1302683)) (node (lf 125908377182403) (lf 136354877866086) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 1130493676490096662) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 327691) (lf 882806693846089776) (lf 1335431)) (node (lf 783720904639398026) (lf 139646433034280) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 1144040757645852730) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 138001998348358) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 9328869434) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 9150539918246993887276) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287332425) (lf 126450951569480) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 7969687068957837836296) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279848181766) (lf 14362001432) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96114251527134608856825886) (lf 17046683720) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 23623114840) (lf 1130496974085505032) (lf 23623114840) (lf 23623114840)) (node (lf 3391803) (lf 828755799320117260) (lf 3391803) (lf 3391803))) (node (node (lf 123158188507292) (lf 136349911810076) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821732469624815622) (lf 1144014369366425654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545428901930) (lf 1130534358420930582) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457383) (lf 8191147084731138834454) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630618117) (lf 94567328596012) (lf 1071964475802632260) (lf 4630618117)) (node (lf 130303739125901) (lf 139646433181736) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 7822338327135587500096) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 1103503967650562116) (lf 7986798647) (lf 7986798647))) (node (node (lf 253963) (lf 1080980467862077524) (lf 253963) (lf 253963)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930389) (lf 8412724220483030745172) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 8781415865796572561416) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 126450682773528) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592305) (lf 14227947604) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 1103463281961631756) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7231817312605183361044) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 819749693805658152) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188648968) (lf 100062672257078) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61030076833871) (lf 1103478676735262756) (lf 61030076833871) (lf 61030076833871)) (node (lf 3482023) (lf 828753601236353050) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1144019866924957760) (lf 48934106488855) (lf 48934106488855)) (node (lf 25233924184) (lf 1130534363252768862) (lf 25233924184) (lf 25233924184))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 14227767354) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 1008923971389489238) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 8191237149027105013768) (lf 3195163) (lf 3195163))) (node (node (lf 10537361557) (lf 116555346771992) (lf 10537361557) (lf 10537361557)) (node (lf 14161600707) (lf 16107044954) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1130485979774369812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 7231916391796985692180) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642884) (lf 14227767336) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524098199620) (lf 105557948629050) (lf 182524098199620) (lf 182524098199620)) (node (lf 139654084812974) (lf 1103490771497566246) (lf 139654084812974) (lf 139654084812974)) (node (lf 3416479) (lf 855785095276511268) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 123154362794008) (lf 7305793449980110340134) (lf 548875)) (node (lf 1333088032240467976) (lf 126450682773544) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989323) (lf 117653784674362) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 1130511270421233712) (lf 2023669) (lf 2023669))) (node (node (lf 1122438) (lf 16107044875) (lf 1122438) (lf 1122438)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 125351037190216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443678910) (lf 6051207670890045292552) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 954848892909928580) (lf 864785690750451736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532509) (lf 136352327729216) (lf 532509) (lf 532509)) (node (lf 140202833862815) (lf 9372063005305799114848) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 8781316788803793485836) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 10469457948) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 136355548954736) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 134702523662358) (lf 16711999717) (lf 16711999717)) (node (lf 3440993) (lf 7969732112650693017622) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 112159246352424) (lf 7305793455477668479024) (lf 1597579)) (node (lf 1417261) (lf 963886874261880872) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1144046255204073530) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 138003608961118) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 139647305891898) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685164) (lf 1008900880974168108) (lf 131954281685164) (lf 131954281685164)) (node (lf 48933972287513) (lf 139646433312840) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 7010501413119470108680) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 15435874328) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 123158993305676) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321433) (lf 138001058430984) (lf 15101321433) (lf 15101321433)) (node (lf 3277119) (lf 7305703363693911605260) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 117661100425350) (lf 864791190053584950) (lf 117661100425350) (lf 117661100425350)) (node (lf 16175177933) (lf 1130500273828397082) (lf 16175177933) (lf 16175177933)) (node (lf 3441003) (lf 972878684648833046) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 963864887317676076) (lf 999917876880851032) (lf 9463472261)) (node (lf 130303739076749) (lf 1144040757645852712) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 8855401031261475225664) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130775) (lf 1103500669249847366) (lf 16712130775) (lf 16712130775))) (node (node (lf 647215) (lf 1035945571099918422) (lf 647215) (lf 647215)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007638) (lf 9150611997831264501844) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326223) (lf 7969786148149640167432) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 105560230330392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575601) (lf 14362034262) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 828752501322055700) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 963864884028997672) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8265096208204882935862) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 1130514568150859812) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424627) (lf 7010510435711887654948) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 13690830855) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 131952938975276) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 1117004865827602504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 6493884492663606050824) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 15301640250) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 9150611998930776129622) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8781541966586139164680) (lf 3326235) (lf 3326235))) (node (node (lf 10537312397) (lf 1008923970718318616) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 126458870415456) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 1130494775867523092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408215) (lf 891813891221798932) (lf 3408215) (lf 3408215))) (node (node (lf 88859811084653856798556166) (lf 15301640232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980293) (lf 1035933474257109050) (lf 13758980293) (lf 13758980293)) (node (lf 24696987758) (lf 1130522264866586662) (lf 24696987758) (lf 24696987758)) (node (lf 3441023) (lf 7305766427282834440228) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523928) (lf 8781623047872106397734) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 963875879145439272) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 126450683035706) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1103500667773452336) (lf 2007219) (lf 2007219))) (node (node (lf 352267) (lf 17046683659) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 954857684640268332) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 139646433181768) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 828744803935240200) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747780) (lf 1116987273641295896) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356244535) (lf 14362001480) (lf 35738356244535) (lf 35738356244535)) (node (lf 139653010940062) (lf 1130484879457419272) (lf 139653010940062) (lf 139653010940062)) (node (lf 3522861) (lf 828744804203675660) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 100060390441014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549855972) (lf 1130511268676403222) (lf 136355549855972) (lf 136355549855972)) (node (lf 3391845) (lf 8191102048734865047574) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794024) (lf 8191327243009885143088) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 1080980466318344232) (lf 3020251173) (lf 3020251173)) (node (lf 14430134419) (lf 105559156654144) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 1130514569895690302) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907278172292) (lf 116557561364552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100067571941522) (lf 8855473077860397006892) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769369) (lf 1080976068271882316) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 7231871349203642138632) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 17046683672) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 131955086458956) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843421) (lf 1103490769484300296) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 8191246158425383026700) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 7822284264148849655836) (lf 6644097059) (lf 6644097059)) (node (lf 1035945575395639430) (lf 9150449851752004452406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 1130512368456482842) (lf 15906480301) (lf 15906480301)) (node (lf 3162479) (lf 7305793441184017317910) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000375941) (lf 94567328989228) (lf 7969885260326791331908) (lf 10000375941)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 9150593972437638709312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 1103500669518282826) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302663) (lf 126452897726554) (lf 1302663) (lf 1302663)) (node (lf 100617327796375) (lf 126456051843126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 1080980466318524500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 909828288926007304) (lf 3162391) (lf 3162391))) (node (node (lf 711654513434574986) (lf 123151745351704) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 14362165334) (lf 4765294659) (lf 4765294659)) (node (lf 195719848296484) (lf 138001058463756) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293515) (lf 7231871355800711905300) (lf 3293515) (lf 3293515))) (node (node (lf 88255274378863047984037892) (lf 94565113888808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 1008906378532306998) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 1130534359360454692) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3408249) (lf 7010528450110397169700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 22541666230281) (lf 14227767307) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040468655) (lf 819749696221659180) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 1026937269984591944) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007277) (lf 7969624018563054534664) (lf 2007277) (lf 2007277))) (node (node (lf 12013723795) (lf 85765799510040) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 16643981370) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 1026943867054456922) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 139646433181720) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 42336097181701) (lf 139653010145376) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504007367) (lf 1103489670777962516) (lf 15504007367) (lf 15504007367)) (node (lf 3359067) (lf 7305793440084505690132) (lf 3359067) (lf 3359067))) (node (node (lf 127005875298467) (lf 16643981352) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 112155286896698) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 138001058709546) (lf 16175194349) (lf 16175194349)) (node (lf 117656804573195) (lf 7969759143044550311974) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 1335429) (lf 94560953106439) (lf 882806693443436586) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 112155286896680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1966284) (lf 123152416636986) (lf 1966284) (lf 1966284)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 963870384875814966) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 1116987273641525292) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348761) (lf 1117015860944044104) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 7969669054559328321544) (lf 3260675) (lf 3260675))) (node (node (lf 47832447000599) (lf 12885426200) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 15435874376) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556818520) (lf 1103472077786349576) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309873) (lf 828752500785184780) (lf 3309873) (lf 3309873))) (node (node (lf 15101075615) (lf 125354795368476) (lf 15101075615) (lf 15101075615)) (node (lf 56630151028807) (lf 1008906378532044854) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644964580) (lf 1103500666028621846) (lf 16644964580) (lf 16644964580)) (node (lf 3539301) (lf 7969759134248457289750) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 136348502523944) (lf 972881985465417790) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 1080981565829988392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522516036) (lf 105560230395968) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 1130534361105285182) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980775231620) (lf 123154631229512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65425170161703) (lf 9150666019036560490540) (lf 65425170161703) (lf 65425170161703)) (node (lf 103972048137830297584074776) (lf 963886875604074580) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244301) (lf 8781397851398063046664) (lf 3244301) (lf 3244301))) (node (node (lf 10330573011789929414664) (lf 1144014369366392856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287656606) (lf 14227816532) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7181475939) (lf 1130522262853320712) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7010438369321756573716) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 963856088204754972) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 100061598515254) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 1130534358689366042) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375473) (lf 8191327228716233981974) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 12214255627) (lf 8781623064364780814404) (lf 13221666949)) (node (lf 3288719399) (lf 112161729380396) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 8855473088855513284672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 1103503968992739416) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 139647037456474) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 139650191573046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 117654858448982) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 7969849198544423469064) (lf 3293463) (lf 3293463))) (node (node (lf 86871821664394) (lf 139646433034264) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 15033172058) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 1103500665357533196) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 6494019607249497178132) (lf 3457357) (lf 3457357))) (node (node (lf 94569074278532) (lf 475176) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163810721930) (lf 9371981917422762115126) (lf 112163810721930) (lf 112163810721930)) (node (lf 140203773452463) (lf 134702523793446) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506553) (lf 828759099465662500) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79790579942186610048679940) (lf 737291) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 1008900880973905964) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 1144030862041055304) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 6493920521460625080328) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 94560953106456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 116561118134336) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 126450951569498) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 10469310492) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 136354743648356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1103500665894404116) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 7969885233938512265236) (lf 3490139) (lf 3490139))) (node (node (lf 1035927981061849222) (lf 100060390408232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480325) (lf 123151745351738) (lf 15906480325) (lf 15906480325)) (node (lf 1974509) (lf 1130514568553513002) (lf 1974509) (lf 1974509)) (node (lf 1138712) (lf 7969786164642314584102) (lf 1138712) (lf 1138712)))))) (node (node (node (node (node (lf 286727) (lf 116557292929048) (lf 972878685722574886) (lf 286727)) (node (lf 26940786663433) (lf 105557411708968) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 139646433034298) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 138001058758704) (lf 811091) (lf 811091))) (node (node (lf 9195012228) (lf 15435874315) (lf 9195012228) (lf 9195012228)) (node (lf 35737416605737) (lf 864785691287486508) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571222) (lf 1117010363385823304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884026638398) (lf 7969660047360073564168) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108525670547) (lf 116553870016536) (lf 117108525670547) (lf 117108525670547)) (node (lf 483373) (lf 126456722931776) (lf 483373) (lf 483373)) (node (lf 105785658228184424395685918) (lf 1144046255204073562) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522857) (lf 7453151215494289850380) (lf 3522857) (lf 3522857))) (node (node (lf 1302679) (lf 94568469331996) (lf 1302679) (lf 1302679)) (node (lf 125908377247941) (lf 139653412798566) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 1130494776001740822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 6493992586751244533782) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597575) (lf 1138728) (lf 891813893100847152) (lf 1597575)) (node (lf 95669055742090) (lf 954875276826345512) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 131948912394298) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 138002266783818) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 125351036928011) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953275027628) (lf 8855401020266358947884) (lf 131953275027628) (lf 131953275027628)) (node (lf 66526963769429) (lf 1080990361923141704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 6272631650169745866760) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 737304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608588390430) (lf 116561923440716) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321437) (lf 1103478674856214536) (lf 15101321437) (lf 15101321437)) (node (lf 3309885) (lf 7453250294686092181516) (lf 3309885) (lf 3309885))) (node (node (lf 15033958558) (lf 139648446742556) (lf 15033958558) (lf 15033958558)) (node (lf 98531217821735768226848774) (lf 864791188845625398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 1130493676758532122) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539303) (lf 882806692101259286) (lf 3539303) (lf 3539303)))) (node (node (node (lf 2483200005) (lf 864785695783780396) (lf 972886383511928902) (lf 2483200005)) (node (lf 97318390243469) (lf 1080987063388209192) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 7896161332227578953792) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 1130525565414785092) (lf 7986667575) (lf 7986667575))) (node (node (lf 647179) (lf 1117009264881107028) (lf 647179) (lf 647179)) (node (lf 101717107957911) (lf 12214403126) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454570708) (lf 1008922871877861460) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244303) (lf 828759097586614280) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 7114014744) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 131955623329876) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130484879725854732) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 6125057704176870785044) (lf 3408201) (lf 3408201))) (node (node (lf 12013887651) (lf 94561892663336) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1116992771199664182) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 1130500274499485732) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506545) (lf 7305703371390492999706) (lf 3506545) (lf 3506545)))) (node (node (node (lf 319495) (lf 12885426187) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 125355869110316) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 9372026958916594040896) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130777) (lf 5460866824533992112136) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812111379) (lf 1117015860944044043) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 14362001466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 8855446079352376918102) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 8781532959386884407304) (lf 3244315) (lf 3244315))) (node (node (lf 10537361549) (lf 1080980466318344216) (lf 10537361549) (lf 10537361549)) (node (lf 15235342531) (lf 16643981402) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130488178797658132) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7305703368091958116372) (lf 3473749) (lf 3473749))) (node (node (lf 1368103) (lf 14362001448) (lf 1368103) (lf 1368103)) (node (lf 182524098199564) (lf 954868679756480570) (lf 182524098199564) (lf 182524098199564)) (node (lf 1144046262788341934) (lf 1130512369261789222) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3359103) (lf 882806693040783396) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 123154631229464) (lf 7969876236634862157862) (lf 286739)) (node (lf 1333091880732508168) (lf 7114014760) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731147) (lf 117654858416186) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 1103490772168654896) (lf 2056437) (lf 2056437))) (node (node (lf 1138699) (lf 16107266160) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 8486367059599694495788) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777753) (lf 126450683035720) (lf 1777753) (lf 1777753)) (node (lf 1148555360443547838) (lf 6124994647185017716744) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 116558702747794) (lf 94562832187416) (lf 116558702747794) (lf 116558702747794)) (node (lf 368669) (lf 139650862661696) (lf 368669) (lf 368669)) (node (lf 140202699579551) (lf 1103458883646619656) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260715) (lf 6051207673089068548108) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 105563585773596) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839618) (lf 139654083887216) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712081639) (lf 138001058545686) (lf 16712081639) (lf 16712081639)) (node (lf 3490145) (lf 828753600967917590) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 116557292929064) (lf 7969876242132420296752) (lf 1335443)) (node (lf 26941055131685) (lf 116554273030184) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1144050653250650170) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 138004682702958) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093893) (lf 105562176553024) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 1035922479141044268) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 1144046255204073544) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529))) (node (node (lf 963857191810515078) (lf 868376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200686117047) (lf 125358016593996) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843423) (lf 1130507969201946632) (lf 1843423) (lf 1843423)) (node (lf 3309887) (lf 7969786150348663422988) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 9371765730346996776988) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 8265006136212335362102) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177901) (lf 138001058578458) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 999900282413105174) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 1026915282100977708) (lf 1071975470918910040) (lf 10000343173)) (node (lf 792728653582860428) (lf 131948912394280) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237781) (lf 9371909865326282195008) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 1103503967784779846) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 1035945568885194763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 12214550582) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007636) (lf 1035944469642133588) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178773) (lf 855785093397463048) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 1080969471201902616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526449) (lf 123159664394326) (lf 12953526449) (lf 12953526449)) (node (lf 195719848542276) (lf 1130494775330652172) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162443) (lf 7969732111551181389844) (lf 3162443) (lf 3162443))) (node (node (lf 55528088969251) (lf 94564040146984) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979607107) (lf 9150539923744552026166) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 1103500666968145956) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473779) (lf 7305658340891777351716) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1368199) (lf 13690830859) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 122610110882003) (lf 963886874261880904) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089211) (lf 828739306377019400) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 1144040758250029158) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 15435874362) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 9371972927815693402198) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 8191327221019652587528) (lf 3195173) (lf 3195173))) (node (node (lf 14832345237) (lf 117654858416152) (lf 14832345237) (lf 14832345237)) (node (lf 42336097181763) (lf 15033253984) (lf 42336097181763) (lf 42336097181763)) (node (lf 13208400242012121219110) (lf 1130496974890811412) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424599) (lf 972878684514615316) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120685952419553286) (lf 15435874344) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832738507) (lf 105560230330426) (lf 14832738507) (lf 14832738507)) (node (lf 202317723713584) (lf 1130525563401519142) (lf 202317723713584) (lf 202317723713584)) (node (lf 3473791) (lf 8191327236412815376420) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 828759099868315690) (lf 1106053)) (node (lf 58827831894059) (lf 105559156588584) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079629) (lf 7114276922) (lf 16175079629) (lf 16175079629)) (node (lf 2056439) (lf 1130522265537675312) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 100059450884103) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 1008900880974020652) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603545) (lf 1026943867054456904) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 7010438362724686807048) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 1144008871808172056) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 737352) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621446814) (lf 1103464381204840456) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178801) (lf 7305586270103599759372) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 117658213859356) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964839556) (lf 954863182198292534) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16108011748) (lf 1103490770423824406) (lf 16108011748) (lf 16108011748)) (node (lf 3424613) (lf 8781397859094644441110) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 126450682626059) (lf 8781623053369664536624) (lf 1089541)) (node (lf 24741897609229) (lf 1144030862041055272) (lf 24741897609229) (lf 24741897609229)) (node (lf 963886882651390098) (lf 1008911876090298432) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147495) (lf 1103500668712976446) (lf 8121147495) (lf 8121147495))) (node (node (lf 918820095354028164) (lf 117656804573256) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 9150620983040286703660) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 9150611993433217990732) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 7305658325498614562824) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 100059450884120) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551833759) (lf 136353133035596) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843417) (lf 1130512367248523272) (lf 1843417) (lf 1843417)) (node (lf 3178821) (lf 6124994653782087483412) (lf 3178821) (lf 3178821))) (node (node (lf 3422904355) (lf 1116978477548503068) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 9371810780636921724982) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1130514567479771162) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 7969876227838769135638) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 1116987274648551468) (lf 8191246189211708604484) (lf 11074117765)) (node (lf 1062946280693858444) (lf 11543199788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 1026926275271098432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 1130522267282505802) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433735) (lf 126453166162010) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 12214681654) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 1144030862041235540) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 972878683709308936) (lf 3211543) (lf 3211543))) (node (node (lf 711654513434574986) (lf 7114129432) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 131955757547606) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 1130507969470382092) (lf 15369789637) (lf 15369789637)) (node (lf 3342667) (lf 7305658332095684329492) (lf 3342667) (lf 3342667))) (node (node (lf 10773348923200854310916) (lf 1116987273641295912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 1144014369366687798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735783) (lf 1130496976098770982) (lf 140203907735783) (lf 140203907735783)) (node (lf 3424633) (lf 7305676355290286866468) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852274697) (lf 14228217940) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452199) (lf 9371765739143089799212) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 116555346772040) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007261) (lf 6051198663690790535176) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 864776894657298456) (lf 14161207443) (lf 14161207443)) (node (lf 4228341803) (lf 17046683706) (lf 4228341803) (lf 4228341803)) (node (lf 69825498701903) (lf 123152416637018) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 1026943867054456856) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 1103490770289606676) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 7453367392674450538516) (lf 3391835) (lf 3391835))) (node (node (lf 127005875364007) (lf 17046683688) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 116553870278714) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974511) (lf 1130507971483648042) (lf 1974511) (lf 1974511)) (node (lf 9060024344) (lf 8781415882289246978086) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 1597573) (lf 94567060045864) (lf 972878685991010346) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 116553870278696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16107962572) (lf 1144037459110920250) (lf 16107962572) (lf 16107962572)) (node (lf 2056419) (lf 138001461477438) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 1008906381149601846) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 1144008871808401452) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882121) (lf 1035953265466703944) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 8191029983444245594120) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 589848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672815) (lf 868424) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556818520) (lf 1130493675550572552) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359031) (lf 7969732107153134878732) (lf 3359031) (lf 3359031))) (node (node (lf 15101075613) (lf 126454307012636) (lf 15101075613) (lf 15101075613)) (node (lf 56630687899719) (lf 1035927976698921014) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 1130522263792844822) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 828759098526138390) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 1071961177267748926) (lf 4630585349)) (node (lf 97318390292645) (lf 126450683035688) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 1080969471201968192) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 1103490773510832196) (lf 8523800663) (lf 8523800663))) (node (node (lf 253969) (lf 9329000520) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 9372026947921477763116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622509781) (lf 8855401042256591503444) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 6494019600652427411464) (lf 3260685) (lf 3260685))) (node (node (lf 1261056275853262856) (lf 105557411708952) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1144019871287591070) (lf 123159530176596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7181492323) (lf 1103503963624030216) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7231799298206673846292) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 8486511165991677591580) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061188665412) (lf 1008906378532159542) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 69826572574823) (lf 1103473179177041956) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408241) (lf 8781623039076013375510) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 12214951990) (lf 7969903275824812474438) (lf 13221798021)) (node (lf 4228259887) (lf 116559775957036) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 9371981922920320254016) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 1130525566756962392) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473613) (lf 139647305891930) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 12885426234) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1117010363385856086) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 8191210127429340741640) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 963886874261880856) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 15301640282) (lf 14161584323) (lf 14161584323)) (node (lf 15906676901) (lf 1103503963892465676) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 7231889370199221420052) (lf 3490125) (lf 3490125))) (node (node (lf 125355869642914) (lf 12885426216) (lf 125355869642914) (lf 125355869642914)) (node (lf 13624688778) (lf 1144014369366818870) (lf 13624688778) (lf 13624688778)) (node (lf 139654084813030) (lf 138001058676774) (lf 139654084813030) (lf 139654084813030)) (node (lf 3539321) (lf 7010555471708161441828) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760533807327459983364) (lf 1138778) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 1035922479140782124) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 117653784674376) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438225983) (lf 828743704423596040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 327704) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 117660629778496) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 1080990361923141722) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375401) (lf 828743704692031500) (lf 3375401) (lf 3375401))) (node (node (lf 4228112407) (lf 954848888546983964) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 139653278580836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1130525562193559572) (lf 16577781959) (lf 16577781959)) (node (lf 3244383) (lf 8191246162823429537812) (lf 3244383) (lf 3244383))) (node (node (lf 1035927981531652230) (lf 954863182198259752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758931085) (lf 125351037042746) (lf 13758931085) (lf 13758931085)) (node (lf 16175177905) (lf 1103500667370799146) (lf 16175177905) (lf 16175177905)) (node (lf 100064618266648) (lf 855785095410728998) (lf 100064618266648) (lf 100064618266648)))))))
set_option maxRecDepth 524288 in
private def p38797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a66d581791b112aa604c816d1551459e3f086d4a2cb119c093516384fa01bc16481f8a2c31edc3744a0d8cde085450985c31419457e33789d513b2170c4e9515d8ace0ea28adc66f06924566164833aa29f0adc1a1914ea2af275c06d41e583ca44dc70e47c3809a423a0f2c7c303ca19c4142825104f244cc717515584ba019c33780cf15721b1c1a1869b06761bdc15b81ea8f8706243e1515186960682410c8210de5452e3378ab9153e448242bc179023d1f0e42b82b7229607941238e1d22a2350c07080630486381412d866f0f860cfc0d0827d02da37c46c0820720ee00ec37986930d5a01f47178135059636928a9c167226945468a58057211d453e14a90cb03d545363f086f2a29707948a4d1372289451e3f186e4a28b19c48a1c25304ae027413c913ea283095c89fc1bb045544f63f0873aa277033c37291398fc61b1289bc1890cde09cc1a6833e83cb07947175135813605624ebc6230c2e01b403782e313ad07960f291338cde06241a5833ea263063c88e41e58cde0794543512d81d604b20f2c0d30da638140f282731c3a08bc6ea82331ac6015c05a827d1be2036415b82cb1b4a015c0ee802f223a05b4896512f8db61edc37c512d9b7a03a40bc80671b02423c6a181350076081c0709123823e01f436a88218fc21ab2307c7e30da107968918e2f069238740c481e50c1e19bc0ef8dd5040637c441082c90681448e0c4866f067e20860f2860f04fa09cc6f88e1d0406077c6ea481f87c20f4240ec7e90f911b4e04e91228d0f0fcc1ed42178d421bea0f2c66f0c42185c4ec89cf03ca085c0cb818f1cca36f427d84d1139a396c10cd0d30919085e4ea89c71046448c70282170432183c533853d103a207c41089cf0cde276436983130f860cec19f82b704fa09cc6f88e1d03d61bdc34d86c70d0e033c06f80e11ac6350c895c04d01091a1e54f83cd0d0e1684894c7eb0f571f943d55127859604b2892c6fb019e1a84365512384f2089a890d0951cc91b4e3698dbd02f236940f2d11f1c5d077e0ef801d03c9447e33782cb150f0d2c19d46d382ee031405f809b02b205740b2815f02ce006c07180f31b02358c6d28041014e1af434d86d3020604d45435077836207aa560c52d1cc52af6079815c95730a5455bc0cf0e2e1f843614aa980aa02d254fc411081a2a7672990d31cb5275e33780d501ae0d0248bcdd510b306e40fc460f8c1e215e337833b0f870d2c71746a388a20442307c60f0d4619ac71746a58d4a1f0a307c60f153a215c6a189d700f6245242bc8570115183e351848f0cde0c4c54d885913b2245c6a1808b8c1e022a48bc66f153e01ec48b460f8ce2187c307805100a6159254dc635221a1a0a543d08f1a851a8e83b8a870d462ae2543c6170c1e442c33685910b1a2aa44e58a8715360a4470e827321452aa673186710c3e183c88f8e5300e2425c1d785650d57007c01981dc8d4741dc731866f153a2b043558abd0b162adc31e853f15521fb435187a30ada447e1dd83b71a863924559c053211d2aa63378ac106261a0a355d077156619bc56083130c42185c2f687bd0d561ea43f386870d0613b427d86031552168424384d1032604a46de911d8136057283bc31320ed446e84b8488a0ef19bc19e8a9f0cde398c25b8916867b18d483b433b867a036419d5119850217a288bc5d70d19445625890e68d531aa439151138c62130433641c58386071431546a7887e1da433186a70fb9443688687e6a22318dc32f510f8c6a1a12886c6ab0fa6198a235c643073e11aa885c64f0c5a0ba433651098c6a198a883c1bd00691d963b2843ea20b190434251038fd21c7a880c51d0ec61f943c550ff884e10fa87ec11d05811f363e6860a8ecb1f643b250fb8cde192434646e18d4e1b8287cc07b09423a7287bc7610eeb1fa43ba50f58eea1fa43e950f38d461c8416050f18ec21dae3f4876aa1df0a8406d50ed8c8e1274875c11d08d9184630f86112111088e13c8222a1d31a042f687e70fd21ef2873c65f21cb1474871c7d70fb21e32870c49321bf109421e50dd803600c41c850db88fe11ec07e50d989c206a40d1818906a1435e077810aa1ab0d8c1ec50d3813e0d8c1ef50d181d6042a867c10b005e078a866c29721971bcc3f08716a19319bc33d50c1a166430424450c780e20ebc32b83aca18b1edc36d50c380e20ebc2bfc5750afe18aa860c18b2166194c28a41bd837a06fc31550bf80e20eba85ec071075942ee04f83dea17319243268510a16f19ac26750b5830e0682859c18b0a2514862798520a163061c0d150af8cde425484f50ad81d60432855c5b50cf542a631686490cd9429e2978420a14b19bc61550a3869e0aaa2f3c6490ca2164a245c2750bcd0f6604f83d8890b122c30d8484a14314d433d509f9a7213446a0509d8316068c84dc5290cf5426624384850cae425a846c09f06ba423284bc07106b60eba84ac18b212714bc28a509180d60eba847c06b010d42361f683d8a1171884309908989d219ea843c27b044d42161e585a4a10719842a890818faa1e563f28794a0ff1884309907d8b6a41ee270867aa0f30f2c26d50778cc21a0c83ac7d320e71fa43f3415781f6055a838c4b10cc941be31d8662a0db10bc2188034a0d7070413b8200a0d313bc833c42b09a9419624c839f077d) (ReplayFast.packedGroup 6 0x4592062c285018a447c04751f5882210348fd515f8cde064c1658340a2a308246e0512781da44c2062c0c5223f0a048994abb80da064c89346998cde17a2062c0c702ee03140358699223a006c043469982ee423c8dc9150818b031c062817704ba019c3698abb15622754540820723f205246928d1b0362447410e802f003600c407180ed0e1a078485d8d150fa2158469c86991a660d5c02480149577031c06280bf03ca1b4c88f913301a6457c8b48d25040e2aea8afc25d03ce019c30f86170cde167c8fa820722be27642b385890b76434c86651f582ee346469c817907be346c018911c818f0a1406347098fc21c226a6d1f51a9a35428f5c5190a2a47962958488a32701ac0465155a256356a34dc19701b51a5e6fe90d31bf51a4e0338261019e1b1c34d86f70d861a4c38b866f0362469483b91550ace0adc506833b14a20d0c2df829a818f023c06381e48b9b027413c8227045608b40d59154818f479488f82610cde0624899834b01a609e419d81a1056e057c06391eb228a02cc8a983db0b9a1a5c0708d251a3642bc2cf8c51051e290234bd171240117368b88db71b3634e407480e10d2d031e33780c3018e103c20a8413232646842e686930d72482c906d0951cb1482e1ed8c6107c200e405451eb8cde0d2c19d82b7226609e4069806704c247ac1e390d307be47bc018913122e2033c363869b0dee481c1038d25234248260d8856903e1481e033907703de15a46fd51eb8cde0d2c19d82b7226609e4033826123d634e46fe80e1040e0254067917d20ed47b63e886f6a3d7057c337834b06760adc89982790312447c0338261012e481c8a991eb0b3e47b4900d201040e346468d80e90d2d47b60708d1b215e29041448ab08d2f019c33780cf240247dc362820708be1a5c68d85190dca427c0a751eb9b12381c8f591eca40f025c0af818900ce098490180cf0d8a1b1c34b869b0e161b6437b92091b12381c8f68165240d482604b806704c206c483b859f040e08741198d10a40f36246b78d25240b04d408f520381c2037c6885201a2e2019c06786c70d361bdc83b8d891c0e47b46fe51f98406081c68f51f5847608cc6e151e580d606241a581a1010a46e400d911c8d631f4435845cd80ce098433786c30de6033c20784132342081c8d285c50b9a29428d0cd3921a634da6acc067040e4792047d11f10aa023c8fa866f1b0e47e46ac408f811e024c04a8da91bae063c8d051f581c2348c03591f49ab321546c38d5903ca47f4130866f03120d2c19d82b723ee117c28c81a71bde118c29b8deca3ff167c6f451fd881e104c8fdcde921a6379a8fcc181212a37ba8fbc065019e45fc09351f581c2037c691912b1a9d356607180e91ab147ce337845f08ce14646f751f18a6e069a8f7c0e101be1a1c6884d59a26236a2630c09f21a60f6c1f98d5898b719bc62d8c610b7e31928f6c0970cde45a46d580cf0d8a1b1c34b869b0dca1b640a7812709a2117c28c8e02a3d71b4c07080df1a4a1f0c6a84abb8da6063c88e80ed1ade44d40af806704c219bc1a591530676354415b8041014e1ae435d86930d2e1bcc38c81ef052e16e42df8abaa3d3118c66e4d4d845e35328f3c04f211d479601d807ca3c719bc3118617031244cc1718340a3c337a42b48e4aa3bf1f8c35d4ab7956e0a5a8eec6871a9d476e15b9076a3b336a46db856921a636d28ded1bd2161475e8398792a3ab154440ec60b103a1e4a8e9c0570169474604b91d300ce064c8cd8e030cde05f48e880cf15721b1c1a1869b06761bdc15b81eea3a701b407080df1a4a44ac6a851d18326466c70184d102fa025c0338abd045a473c06780e101be34946a891bd2381473e116809700ce19bc36286c70d2e1a6c37287510dee07bc0f682b7001e004c1a0814f07a2034c0af83e1014a02ec6a851cd812a019c0d891a5043a1bd48e5c7e30e1545f68be86f6a393019c8d251c78b763402866cde91a72469407090cca38b1b0c3f086b8a387037c11d8296a383026402680b4a37f19bc61285bb184146f603691bb810e46e6339804d009e05d28b9c40f0826392a350c6f30df61a4c35086ad0e8645ca8dbc69b236b1b1c06751b3819e1b0c36386930d361ab439f9173a2e602028d8c0cf07461b1c8d7c7d10e7d46b637d87850e8546ae03380691bcd46a60d5822aa34f447c71651a5836207b2343c0990d0d468e1ac84670751466e337919aa343447413c919f805e08aa8cec2790455466e23f8518a333103c20991979c26434c70851958b3e0d6426883d6957b026c55e5183812a08cc06f8006a2df434c7284855a2de4514369918310aa37d28c9c66f082a42547014e0781c603a48988daa9aab36d48698db690ab381c0f2916f2306451413e818910aa35528c8c07d0002047a8c7c051211d45e68bc80ce90ab01bc11980db013e21542cf8e26a31b029c14a918b8d7646263f187189c0f460c7035187809e02128c2c09f01b5460e13e9132a2f745ec06751818fa21b62630c66f18ce31842e18c5ca2ff1b648bec7d10d8d45ee36490c5023d45e636582990e3b1a8438e5177a2ea36ec0c08d82a2eb05e40be8da2a2e700141d1400784c20a5455c8717000e019403486931b12366438490d3043a167c6cd5171812602546d5516f84fa0264037916d8312036a8b5c5c314d1)) (q (ReplayFast.packedGroup 6 0x2eb41518ddb01c2097c8bc4bad8cde2eb4629831d17d508660c58def01b2045c8f18de1030a36a430b866f0c420bfc9558bf317d6134427d8de904322fa2955c0d9022e478c6f082650cde4a3c6f885e50bd6062c6f791f503324aac6ed834f1bbd4aae0c28da9012605dc068806301c245e4954c22d046608bc6e0cd4f23a63702947c18b1bde036408b91e31bc2188c30b82e7030a36a433786210cfe4a3c6eb82ff174a306426889491bd20474869848d18214a3e0c58def01b2045c8f18de10cfe09b48fa81851b52024c0bb80d100c619bc1158227006606ec11683df1b8237a42688c531bbe0d3c6ed80e1251d4a9e0318205007a01f2952c2ff06454a8e06c866f0bd2163c2f252a18d621c6a8d4c0d901a206ac0d891a8a53f159c2f4529d9c0a492c6ea523b830a03641038205247636b294dc6871bf94a66132825b1c114a5e3f38e3ca52b0364337840b081e394473292938b0e17a2948c59f1cb14a3e1048ab8a51b00e401d8d4f02d635b2945c26d1c094a2692788591b85457606c80d501a238d486983df1c6600cc1a9846722ba0802943c4671821216606c80d510b1245e15b80d901aa245a942c3b907454a0e2b381faa50305dc06c867f0ba60c9c2f5927f86860aaa8fdc0d923f5448e03191910f0a1bec0f5800f0006448a8c8c0630d6a1b748c8527d882a2a7a8bed17d03dd49ee3378bd7062e2e6a93cc0cf064e1b2493bc7b70e5949d606c923ca4e7496c6a45271881a10446cd90d31b3149be70482bb1b15091e06e8d4b069e091c30082aca4db19bc1399214a273005406791390d2949ae365821b0e231e1438852699b8e37cc89fc09d227d499e33781b124ce0c8c19382ff0cfe1fcc6de52678cde1cac39787d10f0a1bdc36581f1019e159c20a8a9f04ea17a2932d2651b79492e0dd924aa4cb0bfc702525782f6024c92b526383c649860dd8252a4bf09bc6eb47458e621d1292ec5f90555496e04c8241044d49660b690d0a4af0c8c0a6872f0f0a1baa8e2d1c5019d495602b824303760772929c6c5019d49466f982ff1c1145663379158a49f0274918524b813a08fc11451638372458a914c0eb00da064c09646bd8d621af26b5c0e9023d318e17f821a985310ac27784d68fbf13bc68547338cde063c139833e8e07109c21e41e7812a086a0acc9f10582492c914922f02b235ac92881e6868f0c1461e420b860a2bc20f3cabd0136188c30b8671030a44748a9802322920b8417381e72462094c142834f04e20aac0fd858f04161c1c38187350fb21f7c399872318c630a418b83469ad70564917809b030a44748a9802f249105669178abd2496493c6c2809b030a05640b28d6b026a24ba927d22f0582493c0ee9251957a188c30b802f037244c4173524f8136006c0c2815ca48b4914578524ba49649361838af0a49748bc04d81cd030a454c88e802f14d64926338825704aa491e137822aa48b0c1458447258fca1c924a6c947060a2532917d22f1ace49148f38d1aa48b49144f846998afa09fc34c5245925e01ec58f5243869e0b82920c601054d48fe3c286c0a47b1804155523b9b4e48e612382a4a46f026412391d2a46b44dc6d6523380d646ea917d22f058219bc5788b8b161224bc6d7831705ea36c41658d83026e19ac6dc522fa45e464c68d5231838209dc115522f858236bc4f8892f026a360c166834f1b52081c6d6522d925e2d1408089a08d3f1c4400a87850d3d48ae6d1867f1b49489e13881f88e0b1f1438242c195ae2bc4160866f063a2e2a5aac18702591fce13a87e78bf61792353c427095e1a9a3bbc2091b4d0b0657882c115ad1c8e31a866085830c1458482c10e46387c6d78189226e44c48a9802f003645140ee472386960b044f88db10e460d3c7044723813619c4142818502ba454c01780230036077404282531a5e08ac10382771bc1023e0478dda85830c141608b088e3f1f943bb42c1a45248ac5c482c116c6190439187350fe61a1418484f31342067c5b742c1855e1c7c3f4879316c619044f8867105820afc08b81e9170216345bc8b1f0fce44143f587e50e4a1ddc18183070612084c26b8a6b1342095430380b30a9e0dcc59947e796c6185c3108b548e3f2d8c32086170c421c7c3f382c10d0a045c5aac4ed09f613cc5aa922716dd48ae32082af0ce219843ea87e50e4a0c0c1838309042629ac4d0825504a202cc151841ca45319bc5c552278986121a912c139026e34523ebc7d90fad488e36580cea44336c455e8d90a43f2af46d747638fca1d8a90ec3df1c6946a61158df697670d0c5d9921d21493196033907703d646a46d54bdf869236ba5d9c66f17660c5418e8c64976719bc5ef83171765487618c8ba0a4370884386870b0fa21f8c37b871920ee469418c856724330a6c2f585dea42f18fc27a8684a427026c9095215831e0d02909c229044e00bc06c911ca42306148a94abd831a2af20b5c09b01da05ac0ad520f8cde0a04905c5f70bc948063f487e7221d1b4636887e30d5d022604489c2818b36ac2cf8db681130a149008855018a275c6ef8203040e372469680510111480606292012416377c10182071b92463c696509fa13e346a905c189050203144eb882301b513fe0a484ff1b75480614091fb8cde45962be85e8a23f19bc84a4e0780ca380c6fd8e070302) (q (ReplayFast.packedGroup 6 0x21549278dc3068a460a5d7c0d100c6396486983df1ca20d4c1ae8baea47f105491f5267845e2a1291fc41303162f5291dd0d31cb1460e927917102ee062c6d88e3b030e316c6c880cf01d21b143f186e522ba134491d515d82ee316c06786c70fa21cfc71a915d21a60adc719846723ed45ce2cf921ca2df45cc729840b1cb5452e71d81951b21449636180ce9b931a1c71a4dc3a532097c6fb4d6ba2e236ac0d889369aab10342088d5498cb15ec7084c5b881a104471a90d31c65314e629826b04da3782629cdf104d238f25edc6871ac52f568b78e58975f4a147234b9d89a2384a5c9c6010841285e17c8c18927b19bc6fb8dfd0cfe134468045018ad24a12123c59f182d08660c3818b043206140bb80d901a2018c6c18d871b46024c12392710a023624115803303763614102893d1b4a09ac50b893701c203749398d8a942f03542b38569075e366249ec219030a360c0c58da301a203642808d890456361c0dd8d85040a49c4123809302ee018c33785e90bca159c4fc893704ba24f249bd12503d9140610c818b1b4649c46c38247030a360c049817701b2018c33782630a0236942f485e50ace24dc0f686fb0f0a1b2c06789f981c224f62fd8d8a926f081c6288d8a8a0308646c382630316368c93881851b0614046cd84d11137167c17d8c168a03091c0c28d83012605dc068806321a60f6c1ef8d9907c200c400f835306ba15a46ca803f07720e8c39d873d0e7e1f843f187d10e6e1a54363837b002a033c21c80e701ba35946a4816d021913c633787e6848f036406881ab036208ac6c442198c46185c08b821909e2285c18982bb05ce091c44d893d0a0203740c582bb13f203a415d826901b20344031866f126e0bfc4d481ef03d6159c0d581ad0bd208ac9348dc31c0a354433f923703322eda4d4c1770df61bdc3c287d10dba1cac093832709ea13ec5d6819d17a9140615d8247113603a4049826902ee018c0c589f9135206b40f586fb0dee1e143e886cb0dba1cac06781270a020c9a4fcce2d1c360d3c5d68bdb172524f610c84f1142e0aec08b86230c2e0c4c1738247113609a403180e1127a2e740c58e65012609a45d78e0305fe27e25d7c17701b203441158227006608b41ef8ab9081e39625cec06304d20aec12380e1127a226c049818502ee03640688937173a19fc20a9278973b452c932822d044d24f606c866f0bd217942b385eb247e07ba44dc269030a05dc06c80d10cde228463286f30dee1f843e887170e560c9c33f8dbd0bca17ac6288dad01c20a6a123c2bb04d206140bb8063040e081449e88a11b5e36b46d3834f2496091c44d92671b5524f61028207057609a40c589a9127a38b41a78e1a93530364337893705fe49a45ce834f175a2edc0a384f31352066c5d74b9d9bea492c6e44937926e2e6a50bc21918a6285c1038e1f1c120d3c93a4a17830a314c6d882192352045c311861705ce03640c58b9d09e2018c6b58e1f2306285c71e8c5124de03849474c518cde03643f34a17830a36c404991a9022e05dc06c806304d6105462d926f142e07b437d87850d961d0c06792ab01ba38d46ab84d124b631448e9c59f1bed285e2b48e3321a638d42688a1698b709ac03180e1019e1b0c36387e10fa21c5c37b829b03da17ac2dc856718b5460e0c28db1012646a40bb80d901a2018c0cc834f24de038412e928f1c7a105455c822d044e37dc8c1822f1aae474c6e5528f84ba036433785e90bca159c2f581ed247f432c14d44f1822e061406c84f1031648fc8f18db0a47f13c41a18219022e036491f820723c649d693a8e08a47f036408b84f1173a086431186170cde314c1738d6b247e0974135929724dd48fe70f91a901d20d0c08b8063251e07b437d87850e864aac71a84d1247d4aae06890d307be38cc1a9846708220ea2947c0d901aa185c33786210ace17a471e85691c660ecc243927b8cd60bba91fc09302ee1bac91dc30d029d1f2e3f287cb0c1535ae8d480e902ee018c337923b03d61bec3c286dd1ad6049c09c84671c7238cc8698e3509a22f5c27a853717a948ee06c866f04ba09ac94b8e0898a7045c06c91e2973b478c71d44f18686086408b86230c2e0c4c15d82e709e2062c49e8b9c97b7024c13480d901a2018c17f81471c0608ac113925b035608b46b081eb01ba00e40538bcba47e1bea5cec66f140a26be18b89f8927b0364103923d1c3522860c58dba89e32ecc15d927b04d20d0c08b86170c4213b427888a1062e13cc27d8b9d173214dc24348a1830a19bc450846309de36e429b8bda914319bc45084ed022e06140bb80630ce6185c338862117a6121c24690d31b6e10341e58bcb127a033c8fb86c7001e1f4437b81eb03e248ec2b39097081124f6869818501b2038406e8dad1a96496c29b80c5084217ec6de44f1a4f605dc337809301d224dc18b8147135e066c49e8bdb09de13c48fb8077179124de074809302ee19bc5d284fd09f647dc49b80771729086608b818501b2034431186170cde18846d491e303160b9c6f08def04322fcc2688de921a60f7c6f3848d0066119c1158dd705fe2e6418c8c1097e719bc93d83150632306210cc18b1bde47d406c811723c63784311861705ce06146d4809302ee0344031866f251e37c42f285eb0432375c1158227006608b41ef8de909a2) (ReplayFast.packedGroup 6 0xbfc42c9295128e396433f8b9d090e395c2318c10973b13c400380e101ba31844a389f91c25251e278818b01b2086400380e101ba216494a924f2366062494282ff030e4a6c268859f173a397c09c8946973b001c0c580e11c3627e629b8b9290b319bc5ce85e489e3062c0c48187000e037410c924f0c2e19bc3108399091a27e427892ad25660bfc60b8c0d18324ad42cf867f247221646d152b59cca119c6d252b38c42185c1cc848d1c76364471e8d5708ce1a1c9438cdca55b188430b8399091a19bc6fb8d891c063814233867f19c113c64fc86210316185c0c38399091a062400380dd01c208649278baf2536372417f8859247213442788e1a90b32f6c42c92838d0e358242cc66f10b148e672d8e590cfe4a0a278c219249e001c06e818b175e06246e482ff030e4a6c07489f9018206148b880d906b213447328d610b3e13c46e99237033248e26e4ce3b1aae13446e4529ba52e1a1c6a44baf9c063544268929a93f318840c58617030e0e642468189000e038410c924f01b219bc2f289f9175e17ec9288e1b2297119c6064baf800e038433780d90bca062c06e8b9d8bf6354c70d86871739245e2fd8df289e3018c01e81af0d3e0882003c219030a03645d780071b6a434c8ae9278800f2ebc00381850432493c8b8817701b2018c48b81870312062c94784f1019e1b143f186e50e161d44959915d256a053c956914aa56b4acc86992b725624ad495552b19b4a4ac471e52b79b124ad6074830902a54ace6cc8dfb1c664ac607492af85fe054a956c14f02a203a417f8d90a55736446cd9291953e0f5a628c67f25211b3636680ce922f2ebc00381850432493c8b8817701b203540688063030e06240c59285251e46cc27882ff019e1b1436487e30f6e1b94385872d18a2245c8699295252e4aac074814ca5570bfc10f8e590cfe0c34192421f85fe167c187821ea52f368c2688d9aa52b39942688a9c922f493c8d982ff1ca63944268867f1c960ca41ef82b7122d4a4e9278dfb22ba4a22947d28f04ca099c719915d1c794a3e9278df71bf645746ca528b88be0eb2944c697081e38128cacd95232913c606c84f124fa394494a923aa50b38cc71d90d309a238d28d9c69709a2380a5d7c1850432493c8b8817700c631448d98baf1b7a36ac9428267019d4a1e2cf8e34a29703a46c44bafa2962ebc62883990432493c30b86210312062c8ad8df71c7a4a1c6c8848d08ce38d42cf84d119b946566fb82671c79452e5d791b318a2061410c924f22e205dc03181170326452c6fb8e3d04ce033c36287e30ea24a1c8ca8e34a50f061410c924f22e246cc0bb8063175e314471e8df704ce033c06c80d501a20f7c91f835d1c6148ae8b8866f250e30640a980e924554a1e93282ff1b12380c33f84670a114a168d98c510432061406c80d501a249e41ef923f06ba36ca93fc3e107b549c609a8120975f061410c924f22e246cc0bb806318a2365406786c90f6e1e045d7927924fe38149388dfca4ff31445d79279030a08649279171236605dc0318d95019e1b143f1870b05fe49fc10d822d250949fe6288baf24f20bfc0c28219249e45c48d9817700c6365406786c90f6e1cb400380d901aa06ac9278d9503f20adc300927f06454a1600380d924814a0e31084ed0c2e0e64246866f1832304426884671b3549e610c924f030a49d60ac9273818a36f21ebc59f07ad49c60bb81870316362470184670cfe13442844d9584ca4a2a5d7d1b318a2061410c924f22e205dc06c80d501a2018c1e383db07be0fb45d78e051bf209b491f80ce975f00cc8d98c51030a0864927917102ee036406a806304ca033c5d7923f1c9236cc33f82ff030e13b41cc86170cde188424692871b2948fe36387d10e7e0d4c019806307724a0c1d14baf830a08649279171236605dc0318265019e1b1c3e8873f01b203540c59283175d47ee15b81f8a3673144209841103163992628cc51000d460e1ef8dfca2b7062c0c48e3a9143456c71640078432001c4508e0923f62152450c219000e22848cc91fb1c39228610c924f000e37cc13281851b5a0bfc8b8817701b2018c06786c50fc61b9438588a11c22434c709915d1c3a167c110821f001e0c3c0a6515d8cde4a4a54fc26505fe00440098153079e0882450c185000e36b410c924f1be60bfc8fd88a11c39245e01981f891430e6430b866f0c42061c0c58d8b091a386c42cc4670cfe3042003c21923f6001a3bbc0632365001e0c28219249e45c40bb806310aa370c003818b1b6238f46fb8e3b030e1ddc6c880cf01d21b148ae87e309a21b9417d8152800f460c10c924f10aa370c48b80070eef103c91f40078316086442a924f1b86460c48b818522e205dc03180cf0d861b243f087b70e2e1cb4003867f1142380c17f8323056e21649388dd2800f061410c924f22e221546e1817700c6033c36487b70e5a061c8c18325000e362417f8d82800f061410c924f22e221546e1817700c6033c36487b70e5a460c19382b7064a1b0c3f087170d5a061c48b8671000e4a2442c803d0412094414a807d1a9a04d45548d6e800f061410c924f22e205dc17f8159042a21643bb8006922f061410c924f22e205dc0318e0524ca062c7328a9f019e1b0c36487e10f6e1c5c3968323122e49c6104822f0529460e03181850432)))) (q (q (ReplayFast.packedGroup 6 0x22ac3958e07813e1f9a5d7c1e51c7922ae1ee872b21a6008493e817d0126018c7028dd71bee09ac5d792b7236e22aa5d7c0211c0a375c13583dd1bee1cac04f827307be0d7495e48ab8db2001c3378341056e381c6c4915f1be90f76395809f004249f40be809300c619c41ee825907b60f7c1f08033003e0d4c1ae88ab249e09c48d98df91be600fc1dc80e1175e033c05086c304a61f8435c873701560df46a6854d03c122ae39583dd04b2035c455826f257e4b3634392c2a57f008430b872b21a6187c2c4809f07be0d7401883db24fa05f4049800700c619bc31080cf0d861b243f087b70d5a1cb491f867f05f230ac1948c25056e16e46168417183e13bc608812d091948fe0318df11ca638747248207007e0ee404048ab804222ac70243dd8e56027c010927d02fa024c03192b707ba01bc92791b31b2a033c8468df9247e0f7a95bc09f000e037493c8bae87bb00841898c530e56027c93e817d0126018c06786c30fc21ae41ee87e71155429601c80aa915719fc01086170e56434c30f85890cde46cc6eb856905f230921eec09f01263814113822b045a00cc0dd83dd1baa0f841f9803d0156358a395c4d1004249f40be80931cb622ac8528dfd0e5638d413e8273115a4b42395c4d1214a37f445582590042396c93e817d0126018c17f867f0e5609c470980e1019e1b243db872d12930d14192472b8042134472d867f214a37f417f88ab04b2035c93e817d0126001c031866f1bd24b340d892b7019e1cac15b82bb252e04cc4a4812d08ee03ac72b813b1af51cae031866f06521cac3e889490dee01d40f552b789a237a40d8867f05fe05f404986c50d921f8c3db870b0e5a4afa90dc45f02654296455825901ae034c01084d11cb649f40be8093000e018c13c923104de38d46f48e130cfe038406786c50d921f8c3db86e50e5a42941948325056e0aec1a19297034204b40af80e30299429645584d104f20be471a48ab8042134472d927d02fa024c0038063243637f413388ab1c6a22b406786c50d8e1b243f187d10f6e1c2c37b872d25a64292456c0e1256d22ae6fe866f05fe19fc45688ab01b54b4e89b8854a59b396c30f86170cde4b3290dc02109a2396c93e817d0126486c07080dd1c26496c6ad52d19bd2384c967c2070d254b362c491e11849429613380070cde37a49668e3506820cfc15b90a4a59b37a40d8826702fa024c17f867f257f086c1858324a437018c04e9231045637a40128033035606ec1358dcd040a24dc2b383af23c142960319077040e389c1a48e128043024c003806300424afc852809f21a621641ef8e511c060d74723803f07721a1c6b080dd2566096413a827f1c3637bc11981b1040e086c04086b10e19429695f80210126018c3378e5923d2096413a827f050209ec70d8def1c76380c07081b1040e05ec96683cd24364292966c0630cde4b2e9628936a593177c2f58231156d432e103829b219641da963c3491c594afe049866f02fa13448f480d304b209d413f828104f64afc6fb92851c6a38241ed83ed07be03841a98de3258b159c960c5f70bbd4afe8f4827b04fe09d412c80d309a205f401080932582434c1ed868707da0f7c1a992bd258617dc031866f0bbe159c6f18de71c22081c95f4de380c610448db8de2a587038406e8d529bc7018c39f86f707460ee46f18e0d0362081c0f652bd89a205f40498063175e37cc34b8dd71bf2037401c8411040e4af2960c27b04fe09d412c80631bfa384c6f480e1040e17dc95fc1b10cde177c2b381ed126e1bdc27e87d1185a1c34395821b051a0c9295ec3b90433086406752bb87721dda95cc207126d4ade89b8e12a567027c94dc3df004e4612943c09d24f308ac0129239813a036a609c3a10eff117c09740218efe008406b8281182638ea010c0211c7644cc716402185fe304c7018025004208aa3bfc1470292024c031877f23d2096413a828104f637246fb8c5b1c12037401c8233238a029a8f4c66f2415460e11780888eff134417f877f004a008401380d70456460a609c00705fe27e47014c0d8502036a3bfc00705fe1dfc8d989f9813a09ec06d4859813a09ec3f3c22b00660f7a3bfc2ff09a2051c0a48093000e018c20884f11bfa2ebc04f83db01ba00e406d83e1015209648e244f18cde09ec90542198d8e1ac404040078cde03640c2800701c2037410c8dad1a961a1c3f392788433001c06e80e1043203640c4818b09e2318442c89470efe27e471d8e591cca0bfc12349f98efe216400380dd09e231840c4866f13f2305c60c8c0d0cfe4a1a606c66f10b227e460c80d90432001c07084f1128e061c6d291e9181a118c27a8e630a6e304a8f4c177030a0864927917110b2061c0c4877f01b2001c07084f1128e4ac437387d10db23694074806308be048403b8bfa93f31dfc06c8219000e0384278894710b20374630818b0312061c30b862105fe364471e8e350b3e27e424391e91c7127e60c48219000e038492789f924a11dfe10c84f1249e03546fd877f173b160c1d9477f81b2086400380e109e2251c9278e05031237dc0c58e030cfe061c6c480e910b2030c0bb80630cde117c284877f192a1f4403b86d90241251e33785e522ba17ec7084859800e03742788c61031606240c380e10432493c06c86170cde188494291b32536) (q (ReplayFast.packedGroup 6 0x285e33f8a168a1319fc28443dd9bae0f746a752799aae0f746fb525b82f60084049801106b2054c17f8324a463483c5d7517f819e45fc09051dd8cde096490551b7a49e19bc28a85190c2e18846fb852b06820b5c24451a784e64aca615c413073219bc003851908be14540318c2b06a60d6485d91e11bda0e9a615c4130cde001c28c845f0a2a018c1d083a9077615a46154a4b9496293c2e18a52984746fc611517584c209ac6ed51658576167c5d0515f80de09c406d515d9c0a0f746b14e5784fe4aca721c3bb0772390a723c27f22b938f613f91649c1b4b04632c0630ace24dc1038c64818305ec04980c09bdb0eec2958e569bc70c3c10d4ac1800e018c33785190a2a117c1d083a90776159c2f48ac089ff493c1ac800700c619bc28c851508be0e841dd84fe9ba7001c031866f1bce466c6c3851901d2117c2398121027237b26e4c567075d30b6031926f1c2e362c09c8124985714ac6f64a5186b2018c06786c70fa21cfc003866f14a1309e1379278929309b4049817b00c6033c36387d10e7e001c3378dfd1bae309c6fd919b12923622613c00700c619bc1ac8a518ad21fce3f983a88043447c01049498a3203a415d891788be47da454c52b0a291fce22f85188e1b1b1c3e886f71c0a02749188df10626314c0038063253a09bc10281ad045607ac012802f056e0aec0968da48d2705ec04980630cde1c34927827f22ba17946fd87f30d261cfc3e886c7019e097c48b470d8cde001c28c817b028a1ddc38687f3233611cc3958dd71c0237cc6c48139040e228615d91228fe71fcc2788dfa8fe7102c192477784be09a46ed470d800e05140bd809300c619bc06786c70fa21cfc37b86930eee37ec386827b253d1dde337851908be05ec049919b0e56375c0608d888e5709ec943470d80c6379c6fd8e11013a09ec1158207035607b2349c66f000e146422f851500c60c941ac83a90742159c1dd85e904f613fe2958e00864b13c46fe41458cde1fca060c0e9057647da010c021064a03048698e51028a1a4c10f8e3b0792469c8ba43c99cca13fc13384130126018c0d883c90ad21c3449b421f8d26024c0bd82ff043d1a4e06e9282843f399413390d31ca2104c04f8063019e1b0c3f086b9043e386c34388ab1ac1087e86986931cca3944209826700c6033c36387d10e7e1bdc6168e6504ce3944209800700c6187c30b8def0b1206c42b481f111520e9c15b82bb08be04cc6d1414580420c9473280c121a63944209809f0126380c9188def04d615a4395821f1c7605ec0a2472b864a380c06080e1256e09bc70d4145813e48c46f7869321a639440a287770e1b081c70d4693a1a639441dc908d1c8d0516003826f2565030601083251cca024c72c814501c2037470d8d61226e38ec1ee8e030b3e0bfc06082710c02428c71640c18cde30ac0708e1b01ba35841ee8e03018239946f781b104421c343e886f70d2616fc3008c268d27030403191a500f2300a280c56918410f76137925a828b00841928e651cb2103c0a28e3b043e380c2cf83dd09ff37bc450885487bb00841928e65043e380c04981430cde0f2470d820714a21a4c27f8a0e8793001c3378273258e0cfa10fc00700c619bc04e923104f21b4c6f7822b06820cfc116826b035606ec15b83431ba608140f586f30fc21c5c14a91371c35051601083251cca103c049806302f609b406786c50fc61b943858145249e380c2cf82ff043e0884007814c828b00841928e65081e024c0bd806304da033c36287e30e1637bc0a28e030b3e0bfc0d88220828b0c946f780211cca103c049817b00c609b406786c90f6e1cb40a28e1b040e0f242f5841d07c20be44a4840f019e1b143f187510b7616fc1e98013126d0f2613680cf0d861f8438b83450535051604e86c50fc61a5436187e10d720c94049806304de496c113822b1ac208b40d58039214a029c1e4814500290c9601080070e560f7428083251bc603746e4827d2565378e1ee80210e5614041928baf04ce027c93e817d0126018c06786c30fc21ae46f188551c1222ac6e44de38e561404616c00717b709c4959432582fa024c17f8e3d04e24b3404f8e3d07be0d741a9803304e2099410990d324fa018c3378671019e2f6c36386c90d9619fc3e887b70f0a1cfc39687b906520c943438253150a378c2e98c2d051a38426f1c2b700de159c0fe4c2d80c6174c1d1828d077238325edd27d04ca018c06786c30fc21ae470e809f17b622ae119927f214914061ee872b0042457c455850101ba372413992cc8a03008439583dd22be22ac5d7809f07be0d741a9825921a649f40be809300c6033c36387d10e7e140413991b71bc615a4047450180422ebc03192851bc2140471848ab813e0f7c1ae835304b2185c869861f0b12084c93e817d0126018c337831305fe0a0c45580cf01ba31845ed867f184a15a48ee48ab84b2185c30f858902fa19bc455867f184a30ac2dc8601185922ae36487b70e5a1b1c3e8873f0c2e187c2c4927d00c637c47298e4911560ee427d83a0811f023c6ef51b7975e38cc6f392cf1c21457e3958e3d813e001c94d48ab8cde309419481e914250f7601083dd1156493c9698df6915700841ee8baf0e56027c93e817d012622ac71e825904f209bc1ef92851bc238241ae856901c2081c95d8e309c7b) (ReplayFast.packedGroup 6 0x237e30b861f07321624010866f142e15a467088de942f008416b83990126018c06786c50fc61d4436187e10d5a48fc8468e5b06b22b02454c3990cde38149038569182a0c74680481f845622a411343258b960b5c049866f064a207c94c8a171bc206c47064a178126018c06786c50fc61c2c372889b05ae008433782ff183222940a98151001e057c10d822d046608bc6e08063019e1b1c3e886f70d861f8438b866f040e41dc63283192431207e003881f0e5637da40fc5cb064a226c12f8cff0d2e375c2fb809300c6033c36287e30ea20b5c010866f0bbe319420e8013103d0c9619282d72532226c010809300c6033c36287e30dca1c2c50b8de105fe22940a98151001e057c954821a942f1b1c3e886f700c619bc10384f1a58a4692192c89b0042024c03184f123ba37dc0bd80cf142e1b141dc87e31bf21b943a885f7211a496c1928ac187a20f8420e48a9835608b4683489b85ae008400388a915823874616919719ba226c6f94cdd84f24a1a616c8551bb6387430f86170ce20e642b4858919fa305451f8205185a084c2cf82151c262abc3438252985b37cc13c92689583483c454c2d70042024c0318e0902f645d470e826d019e1b1436386c90d961f8c3e887b70f0a1b9438587510db21e043dc88a91c22465c560924f252237ca560c0711c123874136817b0042376c6168e1b11b3142433f845f0a0a146c21085eb0ba6159c1d948a985ae38240bd809300c645d470e826d019e1b1c3e8873f0d8a1f8c3a88021000e19bc66e924f1be62b0446c83bb043e22a470b4cdd9c3a30ac66e51758cde38f416b8e0902f60084049800700c61ddc6ed80cf0d8a1f8c372870b0e5637cc928929e9ca30bfc15d8b9a811f081c0474e2588be11dc0608da49bdb024c03180cf0d8a1f8c3a886e5004200dc0028001000600e41e8814f1a0e358c1f0815f045a02f2683c09300c6033c36387d10dee00841038ab903d60adc5f94c2d800e19bc28c847f08be11cc6164d038f961e8267fc0070e5533868e38cfc99bb0e6430b861f0b1219bc7048ddb1c3a386c5edc67f0ad23402560c09300c60b5c94c80cf0d8e1f4439f86c50fc61b941098021000e4944451815301c6004407483a10efe362a50bc09300c6033c36387d10dee1b143f186e50d861f8438b86ad004219bc6eb8df7040e49fc04085670002000c2ef815303d617ac18a829a928f386c2338d8a91bf19bc6838d030b8633fa46cce090792387246bcc5322ea079216bc021000e19bc14288d700de09c416b8a172526251c5608baf01b6237c2e488d8958300840038e50942f09c41cc92b3028a45ba16bc2d7226e172e88f89d685af44dc16b88d704e2493c03782850042024c0038063128e4a3c06786c70fa21b6450b923b1ca2172a50bcbaf2566497c06d45cb8cde38146fb84ff8cfe237c06d43c98cde0bfc33f8c1885af235c138924f0042024c003866f073213fc1898341056e0b5c0a281e5142e03a42e583c90a3246dc22f826723ed1c3638680ce8b970e6430b862109da12342e54a1789fe235c003866f04e20d0416b924f0042024c0318d892566099c6cd80cf1a0a1c3694d86c48b97024c33780e908ce337467085cb23ed13fe46b8271249e0084049800700c619bc0a29195019e1b1436387e30fa21d4439f8a170e1a389410f851517b613fc6f683591a0a2b02386c09300c6235c9278271028a4654067806f0042001c728870c942f37dc5d792b31a0a38d2386c0210cde285c386525fa3a638d291dc271249e01bc01080070cde091c28c8e271ca30bfc45280da9c4f117c0318dfb08fe11cc6c48e0101d204e409042479ca2380c73290d305fe091c72c4e258d8e1f4439f86c50fc61d4437288d7249e0084049800700c619bc10f851908be2f6c1d084ff00224aba10fc02101263994701821f1cb234161ac83d687930f247014a9f9a0a33dc27a8cdc89ff1b1c3e8873f249e13fc6fe49d782f605f471d48d7953e09cc003866f067e0d244eb802111ae4acc0a280db1bd2079404e88d90b3e375a46bca9f004205140f28273000e19bc19f834913ae235c71290d31c4e036c04e88d90b3e37d246bca9f04e6001c337833f0692275c010861f0c2e0e640a281e50b1215a446b80daa2fb45f40674c5184c641da54fca9f0042001c0a28baf18a238cc03890d31c6a474c06d826f113637da8e9c09d23a62362628cbaf1bc2187c30b866f073215a42c488d511ae33f460a8d0101b616ec1378cff1bee0a7c10a8aae953f00840038a9f223e051493e8e650826103c91d9282953f447c01080070cde051454f8def1be219fc60c88dd11be036c17f925e953f05ec0498063028a314c06786c90f6e1e04010866f256e0e648698a9f25820bfc60b8c5118314b060388007257a05ec010867f0a0a146c5c94a9f82f6024c03180cf0d8a1f8c3a8870b0dca00843868a9d05fe06c454f83d1114a054410d83e1014a057c11680bb1ac54ade6298021000e187c30b866f0b124a0c95b856911aa305468082ff257f19fc95ed2391c054ade36287e30e161b940bd802101264ada95dc67f0a1234041cf8c94a56f1c3417f929f8362378e6f18150a53b1cf494dc7e30ea14a1604f83daa50719bc7288e530cfe306446e82ff1bf648e61379238a4ff018c06786c30fc21ab40408003126d))) (q (ReplayFast.packedGroup 6 0x187c1cc85890042001c3378dbd1b5236ec4a4867f0ad2027413788ef01b525260109274928702548fb40c5804205640038dbd2566031248bc46719e1229630b861f0732162470188a9114923660318da51b0222b46f848d782fe36946cd88d58b3e3622456c2bb240922ae8a98d62915338142b48dd6914b19bc7028dd71b1219fc15d8bdc89ff119c93843dd84d2375a1ebc09b02ba008c06d42d78742054689e86ac819b00840038db11bee026c8cf815c811f05fc0c18da3157a36ea010c0070042023c07080cd02a24b0c04c8687115a0b5c0f28cdd1be6167c1eb8a4085af0a04899915682a344dc066c2d70042023c06e8151019a355c5d786871c6a167c52082d702a22ebc010808f01ba355c3438e350b3e0f5e03c8c90864b37845d7861f0c2e1624719856919f9033601080cd05af008404780e102a219bc16b911f1c1238741928e1a85af008404780dd02a219bc8ae911f24f20b5c9278e030cfe25d403a8a4485af023c06e83dd223e05448ae8007004219bc16b928300e24af4192c67f148a023c010866f00f2325216bc61f0c2e19bc1cc85690b12235495f8d0082a3051404780e1000e00840a88e09019b0bfc505808f004201d44a1408f8042001c16b808f019a0c9445281e510aa0f5c20991fd19ba4a2410384fe914b483c192489b80c6432a365ce13081a386a192c08f004219bc19286cb24fa226c17f8c1718321724890489b811e1b2c93e881e8d971a6404786cb18b6207a365c66f212a226c010832505fe1b2c6f782071415226e04786cb23ea081c19282ff0042282a40fd11f1c751fce1198a7a8d970b5c047866f0d96465c20690951c351d465f98bac8d97023c16b8411223e386a192c08f0cde0c9493e86930826103c84a8bd48d2719bc89043d7a3323872192c08f000e1cac6fb83250d2e0f1c20686931c050c96208911f1c0505463958df2811f0b5c010889b02a20c940f2885511ae0f5c04784ff80c601cc30f86170cde282c5228a410b8608542cf85bb147e4334869858887af0b5c0a8832510aa235c0f2889b0042024c0a1800700c6187c30b866f19ba375c1038a451482170c2dd8a3f0b120e6434b91d122d2033c8e78ab6864b483c0a8421f8bd617920a8c89b05ae0084049800700c6172c192924f1b86033c36287e30dca1c2c3a884ff0d96087c0a88baf1c66434c71a91d30b3e0f5c1ea801100260f840a7821d02be08b411980bb1aad05466e185cb01260bfc60b88a502a6054400780e701d2057c10d822d046608bc630881f25560f242cf82472336392a10fc6cb09fe172c049806311360b5c192924f1b86033c36287e30ea21b0c3f086b90042087c5d78d051c6a027c34388ab1aad087e36584ff0b96024c031889b05ae0c949278dc3019e1b1c3e8873f0d8a1f8c3a8870b0dca0084003866f05fe305c60c88a502a60544008800f01ce057c10d822d046608bc40f83c90b861fcc10f481f9b02358c6ea805b01691b2e27f85cb0126018c44d82d7064a493c6e180cf0d921edc3c086c70fa21b646fb8df50d9637ec40f88a380de2e7240fce050042117c7138509048d1b2e192924f1bee13fc70285cb0126018c44d82d71b86033c36487b70f021b143f187510dca01bc0108143000e19bc36590952456087c90d85088d97493c049866f056e0b349568d890a3203a448b44ff8d320c962e5889b0042024c031832518a6033c36186c50d8e1f843f187d10e2e1b9438587510dee22a427f86cb1c6637845d790d3040e38d48d283d70ace0d5c84b8e308d97008462985cb01260bfc60b8153001e086c1198c610d9647fc6f846cb8b96024c01082ff02a6038c451866f1832001c031820720ee469415b8a9d025a4ac227fc8a90b96024c031832518a6033c36487b70f021b143f187510d861f84356889b004213fc7198de11bee01c486982071c6a1b2c84b8e31007e0d5c04083d1077a0f841d98e390836117c239851b0a0638ea365c09d019e1b143f187510ace24dc0d5801304520f4411683e1156e17ac20e44ff9152172c0498063064a314c06786cb0f0a1ee436487b70f021b1c3e886d9004213fc6f88de71ba601c446c8dee89ff22a42e5809300c60c9462980cf0d861f8438b889b004219bc10384ff013a207c56080d70ace25245228a9d8b8616fc60b83170535252644d82070126018c06786c30fc21ab454e8e531bda425c0408e49077a0ecc7128e6289ff22a419282d70042001c33782831c0a1a5c6fd83c700e2252427f82469583027406786c30fc21c5c8be8937056e06ac5f98229045a0a5240fc09d103e226a454c5cb0126018c1928c53019e1b1c3e886f70d8a1f8c38586e50d861f84356889b073222a456082ff1bc22ebc103856923492b0630b861f0b120b5c01080930cde305c60c88a502a6054460a800f01ce057c2e1821b1b0248fc116823300ba285e05a8d629153185c192861f0732162462985cb1136008404980630cde22a46f08df7175e081c04e856919fa24dc68081ab0b76237e114822d156d22a601083250c2e187c1cc85890b96024c0318c53019e1b243db87810d8e1f4439f866f115237c461592bb1bdd22a601083250c2e187c1cc85890b96024c0318c53019e1b1c3e886f70d861f8438b889b040e22a404e88df0bd62adc14d822d17e608a415b81ab03d5) (q (ReplayFast.packedGroup 6 0x185c17383db0e76103420786928e77484c11680970136001c0ae80ed01c644d40af88f1157a018c06786c30d8e1f843e886b90d5a1b6446c873b114a4a346c38d6d014e04d46a7807d04864542452c09700c6033c36387d10dee1b0c3f087170d7208b40108159040e0a5c55c85b917e624dc0f783cb000606b415d80ab1b0a090c6a4473b80c6362c6b888ad1bb50f6e04d800702ba03b4071803100462af41ed873a89ff00840038dbd129236b46db8db51b52025c20784ff02fe023c8cd8d8289ff081c070809d0042056403180cf0d861b1c36487e10fa21edc35687170dee1e0427f8d83057645f40f585b90356237a27fc20701c202740108007233636ec33f84ff005e03ac1148d67045a356414a813b068647c46dc44ff80e20274010806309fe4a9c03e8da7006e00fc0dd803506b636ca27fc021000e466c6dd807100c604b409782b708be11dc0f585071b72000c259808086f70af4062802102b20dec9278949157a23c446b89491b2a13fc0038abd0732185c337862123d513fe4a4809b000e057407680e3157a0e648b7802102b2018c4528097019e1b1c3e886d9115613fc2cf92b524e2360227fc0631ade13fc70148ab91aa3692452c0631bfa366c6bd8e59012a04d4233917e8d97384c6f9859f1c390dee1cc82bd018a314c3658abd122e031415e8c530d96001c30b8abd073219bc31091eb057a314c06286cb01362af4478800702ba038c076839922de018c46780cf0d8e1f4436c88ef057a031462986cb157a233c04d800702ba038c311861705ce23c41cc916f06f62294909822d1155233e31086170732123430f8589012e396c6cd8e5923c2119c46748ab840e0e6430b861f0b12018c4ba8ab9156e15a48df831522f92296709926f1b16251c04b91f686f71b2c55e88f1073245bc03188ab114a0dec70980950362478495c46cb8732185c30f858922de00843378dbd1b6e36a439b8569012e00846d6820701c219bc5288dbb0cfe293215ec021000e0af4365806f04fe391c6da8a3f8136036a365c0210cde1cdc36549c99392271c18b89d88d97447c06282bd14ee026c003815d004600c43658de70af60eba365c0c5057a29dc04d8abd000e23c40ae802301da2eb413d80e300621ddc3658207173a2f541d78ac11b3628fc6bd4bd59b3228fc6bc4ac183620254031856718ca469420686fb1b4635fc3c282bb026a4642365c0c51c2638449378d8b0d96025c8fb8ac108be0ed25d6c00701b52e766b78a3f1b112b066f986cb0362319253bc7770042001c3378dad1b6e36d46d480e1040e29dc28c847f08e6360c6dc817f057604e48914a778042001c3958dab0362025c6d6820701c2018c337808f1b76355463292c8857b001c15e809b02ba008c53b8a9d84fe036a53bc399057a2af448b80c511e2026c003815d01da1ddc8f4827b1156384c520cde91b3635ec1038a3f857604d489149178042001c30b866f0c4247ac04748f1800e454c96148ab86b2102c04b87770136001c0ae80ed01c62af403180cf0d861b1436387e10fc61f4435686950db21bdc06688ab11df361c6b691f324e122ae04d800702ba03b40718abd00c606c400a803b1ae2359410382bb20ed033604d800702ba03b455e8df31ade36240668dd6857b00843378db71c7a0af239bd095011d0af606280211b5a447c0108da9040e47a413d8dab0362102c04b825f01c2018c337808f25950ae694c8dc31be5033609a8d58818b00840ac8007028a03146d88baf013605740189173018a03341378df6818b051400382b9249e09c41eb80c48573008400382b9057a027c869842987be36d4018815c857b0ae40a28c530042056400380630c46185c33782bd01362af40ae83d705ce008c01880e301da09bc214851908be1cec455859f1bd2392c6cd8d7b03620aec09a8737024522ae55e8dfd1b1205fc1ed473b80c636947028df11ca605fc15d81b111b21cde36d87b70df237240f8442984de026c003815d01da038c55e802102b2018c337808f06f60f6c34b8bd51bd2366c6bd81b10cfe0aec09a8ba5023e085436d8a770f6e0a7c37c8be10b7207c21edc09b000e057407680e3157a00840ac8063012e103c2cf8dd71ade362409a82bb023e1b6c3db86c9019e03748a98d5086f70084047809b000e057407680e3157a018c7028e6511b2025493e86db0f6e1b2445580ce857b00840038db5129201c491c42b9828a314c010800700c619bc477851908be23c41e3809f07b60f7c1f0803300620d4c1ae911d1b6636f46d491d9007e0ee420983a90e761cf43a187e10fc61e1439b86950df60df41bd92470042056429e806322e236ac0d891a52412005410282bd057210a48ea48f18cde001c477851908be14541cc814518a6185c31088f1157a4792478c39922de00840318dbd1b5236dc4a4856906b2492c1d48da70e8606b410287850df607b2477c617028a187c1cc858918a6008400380630cde023c47783c7013e0f7c018835306ba44746d98dbd1b7647641dc84130cfe0e8c478873f0fa21b1c06780dd0d0e352a477c617028a187c1cc858918a600840ac80070c4619bc310916f11de2af41eb82e7091a09bc452809512ea167c8f08e591b3619fc48b49758136001c0ae80e3157a00840478da5256a37c415d91f71157037445548ef8c2e) (ReplayFast.packedGroup 6 0x2e8433f85c31cb207c428c86fb08be1e1436e81268147188c30b82e700e60bfc05183df1be2167c5d983cf1bbd0f7e17f82bb1156363c5d983cf869e2fba123c3cf048e1d441e4834f1c5d0f3e2689297057637ba051c2ff0cde225c44c8b9b17420f3426888ab0b3e0f3c0748df11cca06c428c845f0182049c36d86d90f6e1f4434e870f0dce005410d814d006e028c116815f142d0b5e1bd8145057a185c003861f0b120f7c6978e351bc238cc5d7806b0ad2167c16b832487bf185c0a2861f0b120dec15e8623019a0b9c17f83df1bd2366c72d91e105762e7a1efc37b028a0af417f86230c2e03341739193000e348c68c91651a850f760ac806b01150dee0a282bd0c46185c06682e70cde37dc6eb8d891c0a0aec1bd8399212a0f6e3378e0323660f5e33f8bd686f7187c30b8dfb0b1222a417c8b9e82b3188c30b82e7000e348c68c8d2f213e3942066c159028a033415e421fa37642d2066c0cd043d0b5e610814723762702045c6170c3e162404542bda4e648ba045c6010116165a10fc0070c3e185c6918d2f1a72350c17f859f182e427c8cd85890a0234da010c70b0dca13440038d2f05fe00846f14159800e3494066c06d011903166fe8e05081e375c033866f0d8e1b243e887b70e7e1e0406680c51c0503360038d251bfa38142078dab1bee19fc26885050a3646f2064ce050c3e185c6fd8589115224f2062d19b0a3237ec22f835911520ea2039c07304ca098c6f0407387ba37da010c00f0362054c6f484d11bdd001e03980c50042001c1eb4073818a0f7c010c007043e027c1ed821f013e031401080731b5609e43f34073857a00846d68da9040e087c86983c7018a056430f861700e607942c491d9141a274c343914480e701cc05f80c9018a001c33780cc843f0314003821f01360574017919d043e026c003815d003600bc15e80c50042056416b86cb22a6451404481dd1a990b5e90780c4843f0af403980bf01920314010800700c619bc6d48dad040e087c04e86d304f208ac116833f068206ac8a7421f804201cc05f80c9018a001c33789491b560336140833f06820d0c15b821f113501ce03980cd06f613c40038073018a033416b837a819b031400380cd234e23c21bdc073013e001c1ed8073057a434c062802100c6187c30b8da91b6a36b4103825d06f607942c484130ad235ac41b85cc80e70314039800704fa01bc51f842889e3001c06283d784fa0f5a214c0c500e60f7e00382d78cde09f41a082c9004236ba039c0c50c46185c03980cd157a23c4399926d06920b8a066c0e1018a008491a4073818a01cc12c80cd157a478a066c0c5000e19bc12c833f004236a412e8bdf1b5901ce062800705ae026c0ae802f233a033415e80c50042056403180730cde0f7c0f286cb0826103c8fe85c50b7a172434b82071426085486643df85ae026c003815d0046303406240cd85ae03141ef8279019a025404b8dfc819b00840ac82bd018a0b5c1ef827905021b2c0f28063019e1b0c3f086ad019a167c9678de887bf2af48f180c485af0af40628313004236b46db8da905ae103c91842d7840e00846db8097018a001c031866f019e173436389491b561f4414086f723b60d0215ec0c50042001c31186170cde09cc19f83410692487c17140c58042001c15e8db101360574018921d00420af49108db10136001c0ae80ed1ae604d40718023005e031447881590cde025c16b8de1249e37dc15c859f175e09fc1ef83b10302425471d43b180c60ec406743df8816391c71943b180c61b1c3e886d923f6047a16bc021057a488416b8181103d0b5e06282bd1c1200849108db10136001c0ae80ed1ae604d44788d590d5a1f8436a86c304ba025c07180630cde033c090840d08be146471d42bd818a0084003866f057a0b5c037924f0572395c1d89093011d0ec6869809f0042001c214809f000e0ec41ed8021000e018c3378dad1b0645c46de80e10826033c36387d10e7e42ec1a9835d1b660ee41d0845f08ce14646dd43b18042001c0318abd1b5a45c46de80e10826033c36387d10e7e42ec018835306ba36cc1dc8c1285af0af486980c50042001c031866f076202fc065808f0a3242ec48b845f06a60d7455e84751b6636b46da8da91c8600fc10382d701010ec60628777057a434c04f83c70042001c1d891971b6a379c0708abd02ba081c0768bd48763031415e809f000e0ec41edc15d00620f7a1d8c77706f60f1c01080631b7a36b46d491d90826038410390bb06ba36cc1dc927f0d42002c0f6437ba1a6008400380630cde216485d803106ba44746d98dad1b6a36a46d5803f0772038410380810d5a1f8437984f0857b00840ac82bd07b6493c4a48abd11ae0af41ed924f1292026c003815d01da038c01880c511e22af46ca837b00c619bc1d88e4b1b3635ec6fe8135012a13fc067927d241913fe03780630d8e1f4436c84fe87630af41ed924f1292026c003815d01da038c01880c511e22af46ca837b00c619bc04b83b1019e10342079120876300840ac924f115601bc03186c70fa21b641d8859f1bf635bc09a84ffa51604821d8c6c70fa21b6403780631b02394c09a812108be160c1d843db804219bc39b80c5057a0dec62984ff0136001c0ae80ed11e22af41ed8a41232d0f6e15e8c53018a0dec27f8abd0c46))))) (q (q (q (ReplayFast.packedGroup 6 0x14c34c82bc80a7014c0108007011a34ba029c053011a0082045c06f030e0b34096405380a60bfc10d8021249e001c3388d290116087c1478a0b17d60a1c53d8d2d04a206e4144428f800e42ba10fc02106a20a2400e924f043e0264037867104fe0a240dc8251016a066406d4289800e391c69b827f00de185c31081f9059a447c68c909f1a8212348a5421f800e34a4337867104a642541e740538042493c10d806f000e34946fe8df30ce619c48c7808504a2013c02691b900a635bc6a88d4d1bf210240b083e31311086e010814504360236037808c8437493c045c0070cde350c84a828e80e7061c06d4021a23e00846db809700e636c46d48777011636b40038d1b0cde19c48c782471b4e36ac1288203045e2722045cdb1011e36b40338dbb1aaa001c68d806b0686463c6d38203064e022a066c1952335031604e9086811744ac6a5402180e619bc0108e35212a378471d84d11c12001c697918f1b96080c1238e091b9619c46fb8251045e273a010c66f212a00840398007011634e472d8e590cfe091c0038d39231e0332045c08b004201cc003821b0512031410f8d41048f01ac04e918f06f6021210fc40f0eee05ec31186170cde134433f875111ba0b9c0c3821f0126001c12381a1034e057c0b6851b1a2a14140738787029e1cc437642478cde236c90180cf034e1b2428d87b70f021412062c07300420a24045821b051e03141238e02818b01cc010808b0436188c30b84d107921d446eb80c5030e0b9a147c0071a4a427c1e48d4085130a3c144421b8eee05ec04980070c46185c6a18e1d1be23994035806724fa13443a8918f056e0b9c6ea8187216a06b410181a702be07ac28d86fb0f0a1bac3c1814f0a06038c3bf408b804201cc3bb817b0126001c1a1808b1a7237a47098e5900d6463c033927d1b9a080c1939154819b3734709866f0ce237f412882ff24cd022e03983430042001c337808b04360c946918def00d6134433f88db22560332192c21b051e0d0c03380cd0f86001c84f8d410cfe19bc522925523f10336207828f013a1ddc0bd80930ce2056406b80d9064a463c12b80cd04510c9e11d80df15710c96003909f1a82480c33f80cf0d921edc3968781064e142415b845f02660c9210dc28f06861ddc0bd8093000e350c732806b231e49f410d912b1ac5086e6ea80df0476086a147c09d000e34a48c7828f06f70074026924904510a3e003908f1a51022e03980070512022c0628d231bae091e3e18246811701cc01086230c2e19c40c3819905ce022c192918f04a24702062c07300420a24147840f0c46185c062837b05ce1f0c192437b881e031404c802100e60a0c03680da818b019c039828900421ddc0bd80930116091c6a880df018a033a147c0070ce2350c70292651cca463c26882511baa08bc53d4289875a37ca10dcdf11baa019c1018ab882b302743389141044d008610d867100e6008404e827b044e08ac0dd8257035600943bb86230c2e19bc0c385e905ce159c0ac912b0316061c0038d23213e35048fc8d1900ce2fcc0f680e9057626a210dc72b00410566012801d000e021c694408b80e6022c12383ac811719c412986230c2e0b9c0038d251be6375c7018d8909a20aec0458a748043008433780d924150086039877702f6024c00380211a7237a46fe806703620bfc3e18dfd1c2619bc33882531ab608cc06f8a7b04362a1438587e30d8a033c27e920c804301cc337909506f60eb412387c305fe19bc84a80730eee05ec04980071a46056484f8d4100ce06c420680210fc61b1437a8729019e0a243a88beb056e0a3c83b428980da0bfc0bd809306864a9415b812d01c6054c37487b70e1e086c1448a0a848f0bfc039877702f6024c3388253079e091c11980df14f6210c54084d1079a37bc06781b124d50f3e003909f0fe634421d6c2ff0cde425400386711a52386c03584d1231e09446e38a7b046e44ac6a9437b8cde42543bb817b000e34946f98dd71c06019c20684d10f86001c692806b0cde425470180931aa2037c06786c90f6e1e0491981a30a3614dc2818e0108be118c2308d891bf604bc01883ac85af1b2406742478ce2094c6a98d6109a229ec045d18f1a9901ce03980d101b2022c0a282bd04560074003908f1a35022e04580730c46185c0c382e71c3e0d3c175408b8116001c8c98d38811701cc0c586230c2e0dec173814501160e6403980d901a2091c11582d7064b001c3378d231a32350c84f8d4105760f5a123c3cf05fe091c19243cf9c0a375c6c482bb07b50dee0c38072864b2e845cd859f2529032606a808c8117024c03991ab028a45bc0458e351bc22ebc71991a906b215a40c38d9101d203242cf8df724f2492c6e58043002a1a543f1873d2346456a064c145064a13440c58e3a811701cc0c5808b00e6051406c80d501a20f741bd80c9019a08aa045c073028a03540ca808b06f503260648e0280e701cc04e8c2686f7185c30f8589000e19bc6918d431a6e427c5ed8d4085af0094066c01d0109028e8e280aa80e7187c30b8073028a0af40bd817913ae38d46f08df7175e36448cd859f0b1238cc192856902923082039d171000e03340a282bd06f60b5c03880731a5e387c1a791bb034101ce311861705ce01cc33782ff014637a46cd8e5b00ce06c407482bb174a) (q (ReplayFast.packedGroup 6 0x340e13c833e9a031f543314cff8212116a67ec5450a8600d2678c4a70a49338604b80950b49325614f80da98cb176c06d4c638336036a630c72b0ef5316e0dd822498a3025c04a8c2a985b1f5c3d64c2b8a7a169a613c2af063a0c0a610c42709b5306613c92148e87019c3a191af042e46d400581ec982b025c207874a9827026406d4c0d803607725f9c35b21792fbe681856e97d7016405b432985fe0ca25efc05b03c52f6e8ef873c97af0e8c0a8808097ab062c06d4bb3a2ce1ae25d6c62f03c52e9606f83e3008a028a5d0cb9d20620ef48164b9d87720eec8174b9b809a02da5aac5b508112b06329868c957b0634096411f82fe0aec08f4ab981da0614554c16502a92a161ad8a7788fe42f253ad0a103512946298867a949b09d492e4a458cfa1462520c54b0c55092e554816d00aa092c05b8115142f1394506c6310cf5282e04c8174939f139c33d49c1831206824d4c36706ca18aa4c4c40102e202da283c6ef0a0d1f660c487d88f8b092c3e249758eb61de426a494984ea1a32410c1ad254e20840f5494786b611dc85e493d80da064c06d49378a5e069a48bc6530a161a3a478c07f11df1af405448df80b6434246ec1950259236e1a4833891b3006c84748d784ea17e4153407380da01ca2ffc5ff0cf5235620d841d0bfe4282467c5ad0cf522b629b90b691570bfc0bd814c915316bc12a469b84e61a6a452c1971819226e1aa83a09133117c097489786be0e5216dc2db05a618aa42bc47f0765210e2ac862a906f139422b481f837a078a00ac121218a0052172c2e50fe717f433d47e982e6100405b47e780660e4a3f2c62d0cf51b3e09091670d9d1f8e23381268f931f2419c47e188ea04ca3ecc16d03411f460d8914d03d60adc19c47cf849a19ea3e6c4e50cf51f26140868a8f8b100c05c47bb8ca61a2a3dcc56107291dd63ba84d48f6f100433d47b586b60e4a3d7c3ff01711ea61ad83948f4b05c433d41a589c206921afc36106be18aa3d1c6530a161a2a3cfc0df008608ec3c74799884e0dc421e47978cd6166a172c421079a107216ec2dd0c3a0b92387d1ad07450c8e387927706450ec603783b08f231054940478f81224632051c09101451e1e03389368f0b019c8be46a180d21a823c1c09518c5030613480c08f0310348d1477f89d243623bec05b219d1dde03880da8ee70244852476f84c647323b4c007213d1d7e02d81dc8103018c040407d80c601f203fc06300fd020e0318082829b024c0a641eb80ce07aa055c0910155087604a821c829f024c0a741538126054a1d2c06907490e8e03483a2814f024405343d3812e0f4a1d0c06907410ea603483a8874f01a41d341f180ce07c20f6c06703d907be03381ee824f0194093412180ca0482091c065024504960328124823f019408f43d1812e0f421eac09707a902a604880a884430254110475d80da461a3adc7d90f991d5e3ec87a28ea31f643b747498fb21d22390c7d90e411d3e3ec87968e9b1f943ad46f18fa21bc23a5c7e122491cfe3f087b48e6b1f843a747158e6a1c52383c7350e0d1cee3c8878e8e731e443be47378f221da2399c7910ebd1cc63c8874c8e5f1f143d7472d8f8a1e92395c7c50eb91ca63e2874a8e4f1f143cc469d8fd21a72385c7e90f511bee3f4879e8def1cc43dd43118f0a0c42379c7850f711bbe3db87808ddb1edc3b946958fc61a52374c7e30e711b9e3f186ee8c171f3c305469d8f92182a188c7270621005634e80148d2b1a5400a46e585fe05ec13283228dc7019c62846db81d2019442b46d980de489a36ac64d22251b2e33791168447027411146c980b6435a05ec099017902e604c80b883f301bc0fc420180de08020fec06f03f907ee03781fa83ff01bc0ff422b813a08aa112c09d0449089e04e82268453027411446918cde1a42346c66f0d191a2e337868a8d1f19bc34744578c62115a096c06d025904ce0368132816f026405b40b5813202d205dc099017504c60368130825f01b409745658c5e159222ec63108b91166318845888ab18c422a445b8c62116a336c62d0cd9055e04d815682ab026c0aa415b8136056a1d9c07107651b1e1e3821a8d8b0274923408f82f6023a361c00723411aee1b190bc8d3301bc8354697800e350a349c0071a8117a60038d3c8b9b001c69c45c9800e34da2e2c0071a6514260038d288a0b001c6924501800e348a27fc0071a3d13f60038d1889e3001c68a4429800e34421efc0071a350f760038d2e87b7061c1ebc06d22590f3e0708d58879b100c85043c983c216c433d43b580da2d521d7c5b504a10eb68c4870a86f714bc8594327804600c41d743258bee0b0629b8420857b062c29681a2851f14b40d4428980e20ed210fc7850e5d086e89b802082bb1cc43ab40cf810a0084043c273069248f2029c7e10dc5008602980210136001c0c2815d0046006c0438d391a5e025c0c2913502ca057c8a98abd000e19bc6948d192406344468a825f00ca05fc020821b014e1aec3f186c5019e103484a8d408437001c116823324263492029c05304e201bc0108abd0136188c30b818502ba00bc91382e1011b0d3c91e40538042026c0c2815d005e491c0108abd0c46185c173809b030a057400d80230286014c1604085800e34b2029c085000e34e4692859f028a350a010c021249e) (ReplayFast.packedGroup 6 0x1ffe038806d085a1222308c7ff0c220354038806d083643c4408864d0912422c0d1481181aa144a3ffc8cd0c2201c4037806d090a227475d87ff1f7a404c85782e91052081c5c990348fff42bc037806d1dbe3e5444e88cd05d243443ff849d113e238c0f488348fff1fdc40887fe9dbf184444e8ebb0272203424c88029d7701c4036806b1dde3a7c2328eea913b01b43088071090a233475d90d9215e0ba444e834b1dbd4366308806d00e21214404883100f622da75dc06d00e21214037806b20263aec7ca8faf82722022466c61121b201b4038848500de41348248faf20121194336864b0c9e233444e81e91061436606a866d1b92192428b46118c22444c86c511783e244bc093511381aa145287ed0f10cf543ce227867aa1e310842d6841aa1b301ac349862d0cd6435e210841b0c021dfc3f94edf80da01ac74f82bb1dbd3dc676c8faf026a3dc2868c58f08411a166a486848f131e2487650cf89d2068a408c1e91021205e1fd867a8ff7205c3fd46118c2219bc31690cd884241dc20d48298fee20c408e88288c23108432484c90c5a383487d868b08de184419790aea19701bc0358eb11ff208247e546118bfa106c012866f01aa008c15a862b0c22068a857c0d5034d429610382051fb9427e038806b1da6081c8135093802e00940f150879c6a3412235c42508d614743c4c76b0f1141de2d687cc9057127c415506ba11e411600e81f8a03309743c346a18d4207b27efc355076e0e827eac1ad1f9b09ac0f64fc98222042c27384549f8719543464fc187a6173c37987549e4f13440a94f2582f203a40934f1b84c607c2756c05d0725380e0bf81268b0b0e3402d856485a7142c3d189170cde12fc4388e0307b60b4c21686310906115484b85850c553996397877a90e724ac4ce81011681205e40b810110e5396e036812f0052036a72cc06f03f600ac06d4e578faa1e542a74e538bae19443454e51885a196c3154e4b86ee392629e854e9c8f1954197868e9c870dcc2a74e3d831235c23f8c4f30fe2181c3028e3b8b4244a43404e398cde07942f0c2810bc11fc627987f11c5d38d62528e3386ee34a2718c65b090534be29e8d2f0b4138be27984d49c4f14f43c9870b0b4138962dc853f0b4138762da80b304a502f602c80bc9c37411476d83b92095385e75890010772400a709cff3200a167c80548638e9e1f02420c84110c537be0808dee8d9719443654e1184763c925f7c1e917dd38362fb84209c130ad43154e0589863722420c3071081380e216850b0ca6121a700d0730d0537f62db86909be71cdc21e4de9813200a400c809b022205d26f3c5ab0cf5107e20f82f09baf026400c809d0056078c12a4dcb81320274129824f0b66374a445c099013a0a8c6eb48858cf2094a438c4df097e346242fc5d30de6488a413c1d10f9f14f42a8441f9b96034c04f809900320274015862d211e07e46f9834f0696067c010885f10c6209c3e781dd1082379c0e888851116085420f867b09d221c443f83cb1e4e08ec80c441f8b6216ac20f4de7813a37a23e7c34b069e02743e780190056379c2d981e29bf70f2c2d04de99bd237ec17f8fcd1d5a081c7ef4dfb9faa3e1415d8fc89bf30f2c26a4df7895243fa6fac4c10c5a10b468c864d091219cc861481b90361ff408088769be7206c18488629be3191c87e4def884a125c21f446d8c8e047424b810108da43c421f4ded8796169a6f4c099013a026c78d8fc104663f0a6f3c099013a0d3c1274de3803200ac0ee4de1807201f26edc5730c55375e2d782529bab1c9c2a74dd3803200ac0f14dcda1e61fb226bc4f309ad372e01480d102593726326866c9b8f034c1534dc384ee07040fd4a3384e236ea513c0590171287e5198a2706e6287a0e4c1c7039218aa6e0c09504b6488a6ddc1b903f536e629685169b67103c1ac8569075136c604b840d0e9536be0c781549b5b18f43414da78c020d3c1564da58c02107262dc23f18b5368e0c48273069a0ce26cdd2010fa5366684086609b0701b46c14d879b0e0bca6cac5ef1b231a943ed4d878c9a06246c34d8b9e1204e47794d879b0e069a6c4c13502763e8a6c3c4c31b0b0bac3364d8380e212126c0c4d107a135fe02d81108403161c1004d7b8b3e0f4a0a6c17901d205326bcc273054935ce35e80a68ba3167c2e84d71813a09e406d4d6f84fa07e2368c3bd08761b4403f4d6d81ca03a477a46d18da204126b5c06522fd359e02f856103c535962a386590c550eb612d8295075a079a6b1c5650b6216cc05e4d6184b606bc117821c9ab711cc1d94d598a3a1e2c3c687630fae10fc302865e8fe31ce43f8877b0e5e16ec2d086030d011f3e1288253231e05c40b387cf07be141417f83dc9aaf09cc1a04d55a0e61a024d9c9b3061a2f9a6a9c53b0aa135462128491087d353e37d87929a9714ec8ea4d498a3e350e39d87f09a83137c33d411589be1152087c1150036043a69ec5bb0d0534e630b867a9a6f0d8c85f4d338b5e165a697c54f0eb31d3c3d643978eb20fa21c7c38f003e0e5a696c05907ea0d741c84d298ec61e542a7860708793496317867a9a470e1c22d4d1f8cb6123268dc42d08b1346621684569a2b0e1c2b24d118b7616923acc70b0eb1341e3b184f51a0b1e2c28e44d989e613623b2c093012e308421387650ef1))) (q (ReplayFast.packedGroup 6 0x1ac23083b71a7e3b94764806b0b8a360c06b8017004a19ec2da8403109a089473883c98792234269fc0d701aa01ac0128d552156455c1ff8257109a19ec9438d4d0a1123a66c887228fff01c403584f11a7d0aa6038806b0ffe0aa44748d3f9d0a344c74383b711c63a0a474c2a90ffe23a41dc83bb1e7e238c7bc48e9836a13b46c1807100da3d044748f7c91ab118c40442a98ffe06d4038806b055223547698ed71a560edc2ff8ed10ad6108246ac7ff09da360c038806d0c02108446a90471f5223a62318fae91ab0ee41dd9123208615ae85590a0855320d415444699c9a0ef471f42a98ffe19ec06b834f11aa17fc2da82a8836b06d4234856b11d234fc1dc83bb1efe43628a8d12301ae18047e7841c9eff3dfc293905aa1b323a469f84690ad64362892c1b10f0d43661dc83bb21b2448e6aa8e40a1b30eec1dc80070cf642ac297905aa15f098c8e450ab87fa448c20e4d3f91d211a40da856b0a5e34fa7e7d0ab054d23161fe867a8ff30a343fc48b191620a344624f23a0ae0384038806f1f9e3c8c01e823b0ee61af403e5057850a081c45b4d3f800e01c48308e4f077a415c69f88e29b37366c3914f7f804e005c22984e1072123a60da84690ad614bc4744f678dce1c627afc01701723d162d7867a9dcb01c40358d3b1a6a0edc6984e8984064062468c23304763a9a459c8d111660a344264d55804e005c318862f072923a6038806b1dde3bac1db8ee511d234fe013801707f6114c1c848e980d601c47758eef076e3b943498d3f11c71fcc33d83fd0839234e02282330145232e8c18504918316bc2ce48358046005c41a489d8046005c5068110906b18c408847ff80d6009c85d80ce8f9b17f41f8841c8ad714dc234c46922a606d2234c8c10f9a06d423483bb11da01bc0128835084111a644e88c10f9a1844472806f00da01ac4698e9d1d723a242b588e30ffe232c234865f06da45a22b5c61111ca0e7c2b585691196197c86c87d31aaa23a2744d15d11c3139420d489d8f9a1844472806f00d6230c2558e891d723d147718377113a23827a2c7cd0c22239446184ab1d12009c00b839500de01ac75c889d884238342c5889d11c53a263e6861111ca230c25588c1215e009c00b88ed072a0e4431785b1102d23b61dc806f201e10843008f5f173923063e6861111ca01c4037806b1182230c25591251dd2404421086011ebe40c2460c8ed036a3d1422786311d121f3430890af00e201ac7708f6711c20dcc46088cf0b393d9e210844f0c62379a7a2ce8901aa01c446990610836139422a842d0a253a263e6861111ca06d474488c30956133c210807100d63ba40378025106b455c8a788349d13106c1fd8f4491a71f3430888d291db1f3474441b580e206d47bf852f0f9a06d403580711d0a01bc7ab84210c023d7c7b341b5836a0ee44768ab79e7e01ac2788ab69ebf081c41a4e89901a01ec41a48ed836a0eec29785371f0106d60358e89036a14bc30841b580d63a243e681b50a5e234e40684b711c906d60358e870a5601ac74384f11ebd06ce0da81b30d391f36035851b11da184485788d30f9a3d7c743512b8e8246bc86291b5001204827afc41b21e201ac6898f5e8f9b146c3e648d38a36184406a807100da123c25884a50932231c4698485105f436428a47cd8c2244ac41788ed215e18448a8806b004634ec757841b21e21f346bf51718046005c27284e9022545be3128619091120be21090af0c2220bc267863122b7113c3f9482f91da1084300861122b620bc25884a5118d20be037806b1d723b34101882ea2d30f148b2c7310fb9457606a806b08aa10b42898eef076e3b928adc41b09ca3d127aac59d0b3615042b248ed9eaa23b48a9c61122a3133c2278f458c6242bc87e48ed9e8a0eec89088ec9ef709a445048ed88423d141dd83b91eaa1844037802522a623b47bd915522a2455e2b08bdea2ab383482e515380de00942c58bdf22a320f48a7d14f040a08243008ffca29f3f4410386011fc53dee1dd83b9215e01bc2b48deb1eee403a7a2c61122561844038806f202210843008f4520611ffe32b87fe9eef106c87888169ebf1f342674f558c223d54210841b1ebe123c25884a50932231c4698f6589ca34627afc06f00e23d5c3008f671e8b081c7a24f55a15e0ee479f8ab69e8b448441e4f3f804e005c318862f072a35d255bc41b08421804706806f21963d547bd8f6501c2081c55b914b1eed2ade0378f550ad209ac209806d1e7e106c1f084210bd643c406b80d500c2008c012809706b23f042cf8f5f044a08b455b867b02f213a40aa8f44a2970fbc3f950cb87f61fca3dcc027002e1ee26acd0a5219520be41e8d59105d4506038806f2006180484f50938ac2424a691c42d09ca348a896c6350d0144ae25884b3102944a61a581a6a24b18442675123804e005c2d685ab072544868728664a23f0c5c8874445888a131a889c0d5004642240aa50d98ca61ffa857c0d500d619bc28a86929f2b09ac12e8edb0bf23b1a76fc01300062f5a75dc53b0a9d2f6e5ed80a8919b009c00b855d072922ee2d990c8916f01c4037806b1d6e3f3c1048ffa913f080c1028ecc913b01c40358ef10ad23ba2414c20702763d2a408ce93026e39f2401c8031022232c25988b69023127425088ba9007203440184991011) (q (ReplayFast.packedGroup 6 0x158481981b507912006038806b0b9222c479680dd00de3fec1f088010d5e4a9c8498fe090030374038806d1f4201bc7fd803b0046477c054909302be05840da8fe11f8e22dc4108daf057640aa111c84b08d2031c020807100d617244588813118e03fc0388027002e088c20d841d07220e4c43885910ac242340da8831105a20f4419883910560f2c82f42238446424c0da422387f60fb41f0813501c2355401d807100d6172403e86ad0d5e459c8ef90931e46097411188b30fe6429a111c071004a02ac6cb822d046620041118fd6916701c40308f351e6206046d8481381c200ec038806b0b9201bc0368017004a3e447dc8207027601f435786b523be1c744588f1711660f84055822d0476204c7c548b380da01c40378f9104ba009c00b841d072617ac2b0829704763e2a458cd55002e213e4c482e4909711a46aa807100d61724466480180e201b47c58fed01ca047a234c041018e231c038806b0b9203fc06b802508d223345d088c90a6a14bc22e8d83156e37942fe841d0b6216d411287fb11662004427884b06ee124c82a480180e222c424988011e651fee0cf87fa956f232429a807100d61724234867a919301c423490f11191233606a88ad9a7e14dc0d19089083511a631888ad08d12326038806b0b92035433d90a1219e106a463c0d70119069606a84e90349230e271841a916f01c4011825d04d236bc815484d862e366a41ac4010fe506d682b8071116e08147f04041818e06d40204807812a06c434a404180e201ac0208ee91a6a17244038835083643c4844483580e201ac02085371dd1201e06a87b78a6e068a367c65b05cd0106035807101aa009c00b8041087210ec77083910f6e1b3c27081a28f6f010421c8027002e01c4035843b1dc20e4427486cf919a01c40358d351a990106035807100da3a6c09b80411ce634d42e480170d9e02dc05a85b50f6d1b3e035807100da3a6c09b848f01fe201c40484e71a310106035807100da3a6c07288351d4605e43678040906b0354011911c820b230c25888c6808301040b081048fd3138446741b5836a01ac038806d1d3614bc29b8eeb08c63ba22b5c62508b506d622f807100d6200c77484c91a6a172486640c780e201ac0da80c70ad6213455b90f10fd235dc41a8e8500d601c42e48e70906b232420d866b106a3a0e26784cd09ca10b422d47e9956e1084426856b036a01c4037806d00d6018400b80851a5639fc7698eb11d2a3b44208818108ce0d5470686011c363b1c2b483a90e8a3a0c73787e90fe53a0e048825d01be1b326f2c4031ebe1072464c4ed01aa01c4036806b004e008c310861709fa42ec88e848d08ce1da44644d7780d6008c00b86310222344a44ecd910bd9213642680c71bca3a0c298800700e222746bb867a913b001c44e4e839bca001c2b580c71d06106c06a81a3216e20d484584e908b53a0e426800700e2388c86b4e718046005c87981109c1f195c2464de59a7e031a6cbc23b015534fe29b90f0974b1f6c332484d909a2ade29b80c6909b0ee4003856b018e213455b8835906a1082426c0071c42435a41ac8350cd6456c26747cd8fe61072351c537083515ae0638017004e1a8c1c9855d00d60e4422884f1089a15aa351c0c70046005c35187cc902715840f047cd80d613c43e647f98b7e15b23e6c3fb0f991fd6042867a8f9b42ac2b5cd550cf50aa61dd83b71da1031e06380270046005c15484e109c6137c1c887cd022615aa3e6c023002e044c038806b0f9a3a141de8f748f9b0eec1db8e828553031c0da84ed1b06106c1fd82a9100615ae038806b1d0e3df41dc8f788553031c8b8841a818f06d403680c7000e1fd43e683b90776448c154856b1f6d0aa60da87cd08ce0aa4063800707720eec3fc84ed1b06204c7388f689027119c1dd83b92246001c2768d830fe6107469f8e7117391fe689184ed1b0601bc0368f591f26403c23387f88f9b06d415480c7000e13b46c1807100de01b43e690111eae3e446f283bd08c640343fcc7f30ff11f360da80c70fea001c038806d0f9a365c7dc83bd0ad63ed23e6c2a9018e001c03887cd1742383c47147f99a7e10723e6c1b50302031c3fa800701ae01c4030802504ba1fe409c8e4d214242ac82a87f305ca1f3420e8b551e66417c2068225174a200611990208ff30974063820701c206d40c0884d09da360c45083c9000e01c472690530cf60d2c40085fd083a16d43fc88128feb001c2768d8300e2108440187f51c9a1fca3fac4ed1b06200c21080070772448c3f94001882201840c084670fea0384103825d0e9635ac356800100f921360638071055206d42768d8300de01b442690471f5a401c81484671ce3081c418484d80e206d42768d8300de01b41dd8fa92006427c1e4c4631061031e038806b018e02147698ed71a560edc76890ab214243f2063c2a9036a13b46c180d700e201b40358017004a031c2f48d3b1d9a3ba474e84670fe6107473885b50806213411283c91ce939c60358d3b0fff17a433d40c7836a1ffc15480c69a9b172433d48d181ae009c85d91330041031e27680d500da01ac013802311a217dc41a87f3217644748bb8021018e1422468c4ed1b06035c038806d00d6005c012841d11a2172469a8ecb1d36118c33d85b50806213411283c91ce5234620e84ed1b06) (ReplayFast.packedGroup 6 0x2542d2888d0b5e16ac41f8889110631443d98715047a074441245a591121ce43d9871511a2169444348d18e721eac3df85b90bdd169639c87ad0e9e169441f85b30b6a220c437853d0a9e23261b9886a8b4b169444888250122025411e81d111911ce62d288d1112116960498097012a1ce447285a50b6e23b442e863b0cc21f5439288890b7616e42d38895110e1824181c6510d1a0c4c18188608b4b025c04a85a5111123b64728097012a235444a8d11111123963d687d711ca198431d885c8e73024c04b8867111223b43d687b10f561f5c39c87bf0cc21c8c2f786050c6622542db868b09da137443e48ed98a2220c2d9830b107d23963d687ab0fae1efc39185ef11c72254470c5b711ab0cbc7e143e787ce21ba468c0971c4a314444388c98b1a220a463c27103fd1c060e8820d1aa61e5438048b7805e006c0f148b3872a3d941c948b1858a07f243cc6790b5a34641c7484b837207f241ec9a9217d20e62f98d910cc920ce31482e290630d2c6c342a5869e0a921d2c355074920be13d85e28d433b7c3504689832e1a2428a482d83623c6a415c3051239208602d8112902f26cc18283091369205626f84569027203465485b9195920362df85bb194920261bc837714391fee01c87fa83d706b413481ea900f013c85648038a9200d2154c635055120062bd90be8ff703746b9807c8fef25f44c381d113390a960d081a7054a0aac3dcc4e31e891cfe07582c702591c862df86830fda1c843ab82bf0c1215ba111c27103f5031e37386f480d7125c24e84a31995010631b853b1cae198200bc5691f990006037806d00d6031c020800109fa1cfc00b83bb00760ee47c98fb71162088c78c8fa301ba081c3dc841b1c1a0f847df856921263e346cb8bcb1fa91ee639f80010082031c00b83bb00da0ee47db90ab1b3a01ac27e90a0802f01b403584fd01fe01bc74e8e8f076e3a6485582231d26005c3dc8d831d3e11848498e8d040620c23dcc06d00d6345c27e909a8e7f01b4035800109fa010439f8d1711991cfe1dc873f00da01ac27e88cc8e7f01b46aa8d928c2314dc234c63105cb18b4267402589ca116a000c2e50002031c012853708d1148e309860d091911a633584cd01fe19ac267842d11c2116a1e7c5b10c5e0f2627090c885cb009446880011aaa2332154d10d0d0106960d68e88823f14ac289410583ba1592030c1e70e223702000c11f020a14bc6c18535018e018409a804107720eec003806f201e416c8a880011739047e0828535008201841dd83b92246001c4714105818e018409a8041020a13b42338d83101104160828061018e04d43088814820b010403083bb0772448c003841b0842041486588ec820b10842f580c700c204d402083b9077603940378601020a2e748079155079e097420985690d5a459c39f81b5023e366c2e94105808201841dd86650fba1cec20d8421018e04d407f83fb034a346408284670a45069603787b9229e1fda082c0c700c204d4404401790060354038806d004e005c2428105105e0e42030c0c700c204dc020846503490416038806d090a3d942768611020a129425588e4834b01c40368809090a13b4297880d0c2212c440a406180d634ec2f48041018e035403081a5034e14bc6c18eef08ce21e20d2c0ff034a14d422e87fa834b035420d90f12112068a055c61b0c520b9a030c06b1a7617a485590a121560182012c0c700d6009405581a5026a04dc76b41a581560104036806b1d2a0eec7d640ab80d60214020806d01563a546c683b907923e9a055c0c7004a04d40358d2b010a14dc86b4061902e106a012c06b034a010405582a91dae14dc20d804100d602ac0d282a91dae14dc2108d2b010a0184737914b0049018620082e4804b010403581a51daa102c04b83e1018e02ac768804906aa0aa476b806d1d2a03940378eb11a56021403080251a7e14dc2108f950c02444c7638ea101be05e492940ab80d60694695808510020fec23490fc804b0244037806b1d62035c030802523be1a5440381ad1d823aac112822d047e02ac06f8ec688d30694020806b0a6e14bc76b8d8308d120060d28041018e03fc0358027002e106c1c888710a6e14bc76b84699db2118440441a5834a01e43fb41a5818e069402083b9077601ac04280d700de11a48218e2120024a9c1e78fe7204a4904300824914a21082234c0c70076069403e806b010a088c8498d58844742ac6aa8601102e10720d2c1a50d5e477c356873f018e00ec02083bb00d6021406b806f00da009445882231f1e3eb478a85370836108470683e107da17ac3008fb101563eac7cf84130ad209842e7859f045a08947cd42239aaa01041dd806b010a088c1e4c5371eed088e03580850082435c2978d83209a119c40441b58302119c09041a580820ee41dd90430a6e01041dc806f20021ad438e86ad229a035c038806b004a108470685eb0c02386c812856904c2081c14b91c9045a089480e4041818e01c4037806d00d6172402081b51c46400c7d48135044614dc20d84211c1a17ac8a086012096409c13080e1079e1ad438e829b068606943f942238082031c0368071036a3ea409a8e2300d6172482390d70a5e360c46a9048836b010406380ff00e201b40138017118e11a442582231b1240c47d0880108360e441c9852f10e2)))) (q (q (ReplayFast.packedGroup 6 0x45462dd915099ab2c9c59e8b45079633524b6c493095a25b28dbc4990966257a683c4a51a0e4382682c4a51a0944061b884a522021c0a8d9c73b0f8d46a621584ef21d9469e27685a10b6e3e7a8d2c6fb0f79468e1b890e0a3431f6c396856ea33f13b428e4e2f8b6e1a2a682c42706e238bc38183cb0ec6461c682519d884e0f2c2528e2f86e2318621e83e50e561d9a5c8cb3717222c8c5b38b8907960dc47178c6107c9466e2139078a33316ec2f65197803a00cc1c84dbd879636f226bc42709ad2a2e2798a8aa2d3129c25584af12a9426614591508e4319043904bd997b212945e34c4987b6426260fcc1f189133a631b8b869997297c1858afc91db23b464ecb2316e612945a448ed993a23b42588b12993b2c642558b3e983f12c46194bcd979a12ac5df406b993a307c8b4896900d6330264ecccb19d23272665ccbb1996127c6394ce9892a12ac6404c9d993a124c6745191879640aa8c6c4b5231312c448f5187971613cc5b15183896e2c627ebcfd714b945fe8ad8b7316b21274499517d8a7e16e42d15177a2ee247c24e8b14a2ef12cc24c8924a2eb45d45b484ef16b545d627a84f3169945ce4ef830b138545c62668454a2b745a48ad516b94da0c2c5854fbb823a3eea8b4c4b5093612c44a9515d81a2069a8add15b094612dc640515b92aa127c4b64a0b8136282a8abd0bb0811455613782249bcf18bc6f351538b7644b23f8c3cb0fe13c9e2778f2720d1227644e9108a2a33654391514f885a130422a514b8b7e17b28a0c4fb0d01136e0a184daa26b16c484447518ef21d44876513386ba0f62891c0550169444e2d687e499b713cc66d510d8632485a829d053161943e632c85490c5543d627d84f319d13f367e68a68828301ec0a050e58c4a186c87250f1861629c2872c1f50b11338e27d8ce2a1b307444fb4e93a102197a1b5ce9306d5435e32b862aa19f017c02d845a820b16ac08250cda1ca44226cccd991c913ebe7d78a6a9be737cc72450b786ee392c6f9cdf30f3542b62128cde9e6b3cd432f50ab960e0c2c534509f894a0ddc21e509380be0e5282fc5c30c7a1a0282bc3791a51414e1858a6ea0572c041858a62a04329c41858b0ea03b105c9424ffb803e423a7f6c1011269265652f830f13293f86187898a9faf0c2c57d4fd589ea1a027e6c30f133d3f1e37d87d29f8314ec31b90829f7f14fc2e1856c9f6b1cec27a851c9f6303640d04faf86162c227d4d16b14e13e7e324868a9f371a2c2db85a09f2b18dc33041058066007c082436b8a7e170c2d0410586d60d740824f91872215927c5c057016d36266948d889eff19543474f7786f2437a7bac5f70d153d7e40c830910c13d5e24f865e9e830d3c79fd08f010916962d284849e6b1f5438f90689e670c244c847b1813e00d408587b099b713d466d4cff89ca0e2467f48af800222ba798c0312175381e06c8e069e5b1a4c34b867f07b93c9e38f8d049d83129c76086649e470c145774f1b95d60c145814f1795d20c145804f159afe44740ba4eeb886600d2772c4e90fc93b8632083190d053b7e31d86609dab00c400f81109d831f7439d8cf09d4713843f24ea1861226626c9c7370f35335659e8cd516891fb66c987ec9d3f129c2558c989937129c2558c9a9d3326941868b0c99ab33545a54e938c6a0fa61f487ac9d131f543324e738f5639c63df85ec9cdf18f42df868099ab2d1c3f88b3e999f33542df8cce994f16ec2e18ca69caf047487c4cd18b76170c6684b838b76170c5c14e2f884e38ba728cb0115fa2c0c5868b0f1b7b109c71786351b79388e21a862a9c37109c61090f70879347e21a81291a3d38362798d9a8d4f04043534de5803e078a6ded0f50cc136e61828aec9b6f2b941828afc9b6b03640d34db18a4a438c3324daf860a2bda669c5b919a515b61cf856c9b5b14fc2e185a899570ddc870480d901a32aa6d5c5bb153536a6252849119090e2e1c58d9783b615926c9c7d70e4536362df8dac9b131f548844869800221a23acc7590aa1361e25284a71945360e31a90829aef09bc1554c2d985a344265ec499197935ce252849116293566579830913453556324868e983f12942538491190d306e60d85c3183d35365758d3f8612266a69ac99506122b9268bcb830b862e3a5e5c6350c762b725d0caed061226725cec9b5157b0c34182898c956f0c144ee4a5185da38a250ecaf1061226824dac98f06122b7a4d9caf913130c1457048ed894e12a449948eb932223961848ae0919b103c7e0478f81be1e3a43cc5ab10f1009e01388cc8ff318f43fc432984ca0ca2468c0431b2d1fc62dd87f0919305f479348b18c623942446c27322d911b6212846c9113062c6dc478384ca1e0a3c0c0690f01070e0e188b090a7064428a4825832205523d9c187025d0b4e32982d2840309fc100477381e62af2399c0dd0ee5063e04980971b6e434c6da80951b56493c6d488591b7a187c30b873282b7056c01891352176063c010402781ae01b401390bb00de478c01047b186ba116a39cc5690d411cce2b48589110d1c5642985b311d50fa63eb8660872f06e40fc423d87d2223411e871510d6025c04885b30b6a220c444886f06e60e5c6284715907e0a2c41245a59c620f6a1f4c097012216b42d5888910de220c62887b10e6623241f4423d8122) (q (ReplayFast.packedGroup 6 0x2a8e0178c0c844f05cc2d5862f252248ac33d84cf232617a421484ff24ea08ec11b85090a0a0a841134a9786ba00d253fca9715d50aa615484f314fe0c1c5314aa195422ff42558c0a9543129c9434a97a2121f543b1830715462a8454b879915593dce1ec854306ba15925c8cb9116e6306c54d4b919722442454d87d320e63dcc8875295860e29c25c8cb9116913e4600e80331f214a4e0728120a5230a8c12b4a8d8f860d2c0424173951a18bc2d5817309ce19ec3e18085069618bc2d584e70cf634b6343802082e72a340b98d2d09c648aa682c2790455306e60d830714c929fe5728ae915c234145714a7b94fe29ec27987ec97e32fc45374d2d8b561f0c317867b0c3e02142b28d2d2519232e36988ca82e72a340cf817297c7167c10e41738f8616ac317858b17c605cc33d86210c2e133c6bf85e9006203ac0359255a17e12225f1ca8d0f8605c492a80570b5618bc33d80850a0a2f8c0ee80b3251f4a14946c34b00412f8e278834302be06e42808263251a0f7c1a582f107ba0adc5f1528d806600bc898928ba176008293ec36907b149ae17182df032604ba6d7cdaf161d488604287f2979b10b42664bc78c4219ea457cbcd09622f1a424c849061622ba8c3c37107d52ac676b9029040e401a557cab10b862aba546ca8d0f8616ac317928097c70bfc9104a8d951a18bc27483f317c630be0c481a697c700843f94a91985e0c545f14a8d9522015c8c380b895172a2c5464a918b562a442b2922b0c3e3492915c4e90835240617f8900a15b40f4826867f209d330e91590ad1985461e3e185ab0c5e4a0493e4f73a30e13cc2e18b60978f2eec5df84a7178d35ce6b98f72976b196406b862a97472e8c5da4a07862e2e52502c03b00fd27ee5028a13062a286a4d7ca07135e27ea852d26b1d5642947e5528789622fda8ffc2e301ee18aa5f8caf5042a2e22548cbf10f5d213642682a881af0ac494340d580de035c06a47af80b21eba540c2c70c552136548884d14ff29fc2e18a80952347fc5485289804219ea93ac90f193949ae93a926aa50f0acc01a4bf18ac22fc2503c319063a281a941c27f03f525564aa8951096a31ca4aac4af094e25525f8c0b322662fc2940c9651b370bd40424bf19b361f0c27385ab0c5e0bd43fa4bb597e20c745da4d9b80b202cc3e185ab0c5e0e440198d9b2502094493e822b12ca09e40105281819e19ea93ec0b30835337e27a8cde9b3702cc4614c1da00e3fac1028ed68a3f1c8c1548d9b0fba0c5c39d851f1837306c60e527989ce1fca93ac20904063ac2939c4e720da00d4083845698ab2adc4ef4c4b97ce286a367c6890a2a14440ca86ce97b338c432d862905bd2e6618b831917312f3e5ec8bce983f307c6208c4b094a315260fcc1f0956129c61b527189562fe2937c92709f624926b9cd731f6549b693384189ae704d476e4c819ae6320251cc4f509e628e2935cff9214a3b1a934c2b506bd2f9e1828a12822301740884b0d961a0c1457a4ba997ce0c745d44ba386320c5c5d1526789c61f92932c0ef01e218aa92fc2b305bd44060c5851699d313a45aa4c8785ea0b7a623c3171b192c0e5818af916022bec57e84f32201035603680d5067e0b7254ac6610e4633a24b4caf3060a2c2a3f6c7ed22592596271867a9297311c24a8c47095e252a4adc96912b612b424b8c869223248c25b8b12921f244425584af121d244654a84b71221255e4b284ab095e255a4b2cc77096e25924afc4ab096e257a623cc33093e311a65cccb90956125463f4cb99972127c6384cc187e219ea4b8c493095a24924b4ccc112d2128463d495b92b6124c4b848dd89122374241525d95f2496e29e8e429093000442452578426495a3fdc23b0ff5495e1e385a68beb17d4345525186b60a22925c53d0b4143ae27d90eaa48f04747d652418b76365488450eb885643aa636c37918d948fe2858e52a47701ec7575235a466245a2b6c5b90ad939c63ca8e70a46720c47024c6d86ee31b2635c37918d53e9e3358fa6a4631cdc86f4c6b86ee31aa915c42708563302118c5b90461489e2738456a443039c92b521f896a247a90ec5bb21d1200e32b862b0a8f151c401497b894625ea90dc38108b548663f69152a42b07447004ba5974a1542909c28b042148262dd9208a41b364c38150818e6a1ae25d2c727174908c611887bf0f2a1eac3e78235846a47f2030c25b00c1380632f90810f9d1dd63ba87928ddf38043de450385ae1bbc2815087894a421a905c7310f3548260e887cf10c608c2903c4c11a31436686c8a70a40b13a4889475989ce453a11cc2910bdd08c629e85ef046208e43ac91fca40304d47d151ff8b862a3a8fec53d0b4547ee0e888fea3eb218c2f94e359c6a39c28f9c53f0c8a16e48f5c1e90add399673285a0a3d300cc21b51e58882364c72451e387960f928f0cd290e8e0f128eec79b0e620f128edc4a5216d30a63248d848ea310ac2778751185147661bc870323ab364c2aa51d386f237ca8e8c515090d46de02a8110990346dc637849d12a125b64b68c81092e25528e7c4ad163147362db84ed1f3d0fa631b83e91c49180e3bc877b0fae1cbc33086030b45472613d91c690730a4441c51c79582144c34851c5a36614723c4c7890a394706328868ca37f0db47aa51bd886618aa8ddc28b1071) (ReplayFast.packedGroup 6 0xb8c0c991ff116204ba694cd291a013e6e29e83cb1c921dd43c984ed0e163e6a3f3c01d0fcd4ace2d982569ecf13941c384548a1f194c287868e9b130dc46c442bf83d20afa14ac06305293a6e338825111950a5603280691d35074e070825b035e00f41178209052a3d9c0e952b183722f7a934d249041249a2896c4f322594abe945835d00414ab631a8d988eeb109c29e83790a9e0f2c3ba52ab9c9612ac74952a990e2137c25f92a780ba1152952c42b1bf1317e2dd85a28dcf1bd437381d297db139c22d4bb198be2fb418e8bb08e73104c39c52a1869e293294fc27b04554a66272845ca52f06548de851906563f0a387c3b706aa06c4209870e9e533ca42f9528995a6074452a5249807a4922943c2070df14a0e017810aa50303a40905275837a2f7a506c4df1419053e074814ea4d34a8414a52558aee18aa924c20900f948ae0ad83de8bff17fc20e521788ca12e2901c03900fd46b600d91aca37b065409943ad835e08bc1d651ad80620e4a8c8c033006249a24dfc929124a13d449a49ad832a14524c0c9ad130207a44df517b838209dc0fc5179a04207fc07b80d9025944de325864d03fe0364099512b830e069a113c0f3044d443e1b18288a20b003400987868b8316bc12844f78b8213dc34050f581d604c2860c27f03fd42ae0c98132a0bb0a142f950518c6e170c3404e9f8c52187424347ef8b7639c43e7432386e617b4431854e85fb1cb43f741e7886a12220dbc2fd036e0c8c0f345518a7a1c9c3978e9f0aa139ce73985a09b9b19046e69104947f061451f421980c60862810c1c503f9208e04e8099049e208a80dc583212d405e2088fde9fb3027413b80da9fa7102c1ac83a091e30ef41f188f08da300ec36847e383021f8a7d7c7630e8d3e4607080809edf18fc6e69216857f0abc15f4f2f894e439a794cd910cc13c7e75885691da53c563ca87ab1aa63a7e8fe81cd04260942728c1c90455161e2c39282865305ec1944ce9816633a2711c66f1bcd0e2e2da838a9a2b16c468a48d181be23423ecc34b0fb11ece07587b285a7137c169479184da1e42708c06522f51f4613187d09c0f01948954829840a20a26cdc5691b6646b40f7470f8ad21c3c00b46f98df21acc03e800303d9043602e90dd021935e6324868b0502355267cc6510bba1a3266fce290cf5306e3378f44979f1a343478351155b09d45ea4a8b86660cc406d48c39d3e31dc2588cc6917b3dbc76b81351f5922be12b8255053a08aa407c4f32209201606c85e48feb026404f840883b704a492a40fd8c36187407e417382e612c425a880482e7203c25b88bc81ab065c19f409b915e2f3a047c09b011e05cc46180d5070e0bd4545918f1835035604d808f02e616ac3178aad1516076c17a80d51e7e259206ac173011e026c4618aad05ea2a2c0ec81db09ce16ac317915d19be03543fa4cdf90d2026c0b98aad1516076404782ed118645740ed84e70b5618bc3fad06d08b6479c3fa4c6987b20082556c09b118605cc27383851559306e04284e71bcd2ab62d5862f0ac2095c33d8ab307b2033a461c08f05ea230c27485ab0c5e464c3fa48c3811e0bd404d81730b5618bc4618aad03b6423c3fa4c0b830a44725c8d0f519be33e2548ca9118d12abe9428020955b2a2c2d58255013a18bc2ab8c0b249219ea54dc54518152a2e2d5825504ae159414f85450455216632d91bc8b4b2cfc3818b5c820b095412b829f0455026e2c5808f20a6026c082848f011e16ac31788590b4929f64f483cb13c521664b2884d0c4204522d2c105011e2ab42d24849860a295a2d2c9b309562bf2154c9e1096227aa04dc105091e0aa404d88ed031b1154216917e8137023c08282a902e623b482983850136123c0ba844b22b642fc2d28515032a430204dc38d070a026c247884924e600bc88e818d0322425c242915a909b2acc6cd4105820a105c42640898a120224214484da50a18bc2d581050552023c426918f250121362d5862f12ca187c2b28d79172225921b5c9e513c20dc44f14105820a29f2150c385085e116a082c58b05420aa40b985ab06d60e1c204810522ad0dae0479053011e21341858faf2156381c1b5484d90b22a2c4264859909a216418b8a9b155e13cc60d4d799af24a22703cfaf23222bea606c6571c45302e2d58f9096072c0c8284bfda02e38447e94b919566232a54bc09f152d29ee53d901b1e5e08dc7f14a7d811e408253dca7b045e08ec7944a7b9e3e08cc7ec485994f629f2150caad055205cc0478859054216ac3178e51078e10242b08ab30fe6232e2848021119613fa150c08f05412c0e82d867f20b92ab6182830b14ad21660478d79055218bc55680210bfd147e08283d88553139c27188ed011e139c27184e90543162c8108b031722414c28f867f0551089e0c6812e811f067c1a181730b5617ac317822709ce19ec150822d05464a448a2825303b60764010924f04562164798908f078e434c70391ab04b21a5c88e850907ba1b0c28a8413031e480c0479178854318bc2d584e70cf606648c98429054214240448021155b041485d40898da602241198504844f05cc2d5862f044e48ac33d8aad0546451412980211c0e3cc478a4aad8332133c150918f0bd2142421492750466141453fc1bb04510a86150913725660082154c2a914fd))) (q (ReplayFast.packedGroup 6 0x351c6a2827105491c3e8c98e67001a351c6a28ef90e1e081477f8ef71b4e0d3c12490a1034d1c3e3008ef90ace3bfc8518da704de08b477d876f0e1e167c3c8cf030db7423478345d184ce2f8a2c3cdc31df107ae10b882c824b00fc78140c981b21804060c2a7011b108483e841c80ef104403b8f04801b1e4400681891e0101de20a840d1e1a01dc783400d801a049203bc36310010036006807701820c94786400d801a3be415d80c9001a3be406c86dd042e07ac1038efd011a3bfa0f5c00d1df20aec0bb80d91ef607ac37180e11dee3bec62d8efc876317ec21043a781c2464c733432981c249220e0cf03212e3c12064c187030a3bcc36d8ef4801b061c064800c80f34c14780400d801a3c347798e6700ee01e2006d31f0372070477d800d030a062477a8f011dfe0bfc95082ed9df63bdc77e824f045e271a03cc1891e02062c78581851dea036403c81fb03f24c7c2b382b71e1a1b6c20a826d0dba0ec410f86f301c20ca203cc1891e02061477a800d0382240477d400d81b20bb4006906b00f24c22176c0791de603641768e67211e00742e881f885db01e477980d900ee3c3477f9307059a0e5a03cc0d900f20adc0648e67001a01dc03d8f0d260e06140c581b91b7635b478585870ace3c143f1846708221b7c3a283a680f303640fc801d037201e48478e6700ee4c1c786407981b207e400e908f001b0364733800d1b763bdc1048efd00f248f2006c00d024b061c779400d8afa3c342c18f050826399c092800d03163c2a092ce6701b207e40dc8ef704123bf477f80790556163c17640799cce3bfc104834f1df9003678284671e1a159c0bb82b7024a1b7c3a29277075201e400680111c2209b413391171e014c7e06c931d8afa07ea98dc3a51e054c1e77b8209260e3bf23c8c0c91ccd01de03b80c1830e362a03bc79100c603640c38185031606247798ef51e163c0403b8eff1df24c6c06080e1011a3bf2060c26d0cfe024c0bb86cd01821bdc22f84670ba63c142b383b28f2310543488f0b032a362a348c413082a103c7828f0b256e3c1a194c7911df901de0c48f0103163c2c33f81171b1616dc032832900ee1a4403a8a24a4ef119c1d3432983123c04136818b1e1619fc20a81851dea024c0bb80d905ae1b3493b86f72636174c2b381ff1b860adc1948efaa63717ac160530781b217e4980c57d0bc50ec6074809302ee03641d852fd856e07e288bd3071df5370685f835b1e05002e2b382771df609c477e827f1e1a019412c8dc126221bcc8d7800b0ba617542f5859f1e0e160c78283a906aa003e97e841c8017036433e867f1e1614bc28b400982fe019415d8009236a47dc8f6800f03e10026004800b222d406604a81b1034a4c0480c531984b209c41398ef91e0206c415d931783e244bc79253159e1a104c2078f0521a63c1a4e5c24f045e08244e55091825a3bca7fdcffb21214c4e1dd852b1e114c4604a826523694c3e12e82631dfa48e477d530d935242f2985c17f26133bfc1668ef28e33065409745d1859a3bfa18dc59f04b602546b0822f0e26472c37b871924a6174418d8298a60f45ec982c2c91dfd449604a9124a607080c980c20725f63bda97fc569082646bc8f683a30026005a97ec3ed1e054bee8c78e6691433bcc6c588a0a577351c6a2867aa2d33a4477f4f13a11e399a748c177076a03cc0998ef502f620c47804ddb8ad20d5420983a88af315e46ed4cc58b663d524aac955184b45a425b84b112c12f7621692ba976312bc25a8cc486170c1c1858ade97472ec4612831517b92e7e5d88319062e2e7a548cba3152139ee73d81371d213c3e7878237045e3c4a787cf0f04663e1a97cc65b090d4bde48589870202297a97ac82b12354bce20a874aa5e3015408952ef80ba044a528c62d14a14bb629b84cea5d7016496045d184ce1742703cd6b1c0e3fb600883a0989f14d420d4c119fda269a503c319140d2f4e6088bd3062a313a974c30d060a26c26ebc5af1bad3afe2d88ebe887f109c080843e9d7f13941c387f49d53138c86448a9813202744544e658796399426a41dd9b960772736c23704663d2a735c5b521111e3e01c878e9cd339ac7548e69045e39b2754c233046e3aa2753c451072939ae7358ea704763afa84cc5bb21314b9e019803105694b962d787e49e5b139c711456b89ca0e1c2b58d149d273a4c7244159816616d41518e1d211205648a280d904f614541238f2c9a4b16cc6924d978b660e346cb52e3816e0952970c54503b2345235ec6bd0e654b7e317862d0b394b764458840a5b703940c081208f4f27ac5b581d114c91aa635487a6a5af18042ce52cd83a2297a95ec631167d327696b8c9d095e12dc3188b12993b04ec3168631257a3274316863125b610ec5a452bda59a4af296dc62d033e0bd47108ab31a554b5e96b862d12654b6602f81e300660e5296bc63125ab248c969c4ab123d4b460a88fd2a59f0fcc20e481d903a153a966c62d095e04044d252cb84ba07b2964c6ad00f94b1e5708991028e2c5a962c3ff17d5477e8ef80a880db4afc03680daa58718b431888eca58318bc31887a8a57f1834309818b030e121a95ec62d0c622d22036c60d0c2601b40388488a57742fc24651eb8c8a47aa95cc5b90bd915461428550939f18c44e752b788e61aea95ac63105be) (q (ReplayFast.packedGroup 6 0x4c4477d82770285048e08f8ef9024a3bf41d382b7002e3bcc0c080871e0a119c27680131dea03ec01781fd03f2383c005411f82463bf40438f05023e3c342b490db010e3c1400b8ef301c609bc1398efb1e020aec0f087e2823f048c08f8efc828700bc04a907c8247006c0918f1280eb15a4981807482470e9c00b8ef30302021c782846700f200bc10380750ad23c340918095253e3bea091c0171de601e40c08eff010e3c1423380e31ad647dc6c582b705763c041a5927a80eb1d0c88283a8802701d40098f0d023f008c014800d04ea036a03acefd21b60e9c0098f0d00ea3be400b8ef3010e3c14018828104f63c0477d82bb0af207b2009c0751df2005c77981790126021c78280790ad2104c86d811f1dfa0e9c0d280131cce0aec1008f00823f436c0438f0500ea3be42b480171de6003413782731df63c040d89319057609ac22f84651e1603f608f8f088027021c7828413002e3bcc0bc80790126019436687452446085c03a8ef90ad2038c708878503e2004c0d683a31dee01ec97d4075805e03f403a83a704463bf203ac0fd024600bc0a1827704fa3bec780807503d9050e07e8e908247021c7828023005200342098a9d1e1903f601780fd04fa4c140fc40fd802e050c07e802f02460e9c77e86d904e248f415992428247159c780857d1e1a048c0438f05082607b49278efa83db021c78280171de6024c0bc80e300f247dc2328f0908ce3c2c0329223043e494c8a388ab0dca057c1a1828e8247021c7828f0d0826005c77981790126019403c80e30062003415b81251dfa0e9c8bd925324461b3477d91470de61d1417f90bb1e0e0d642cf88c907521754785845f1489021e00b8ef30062351c6a2808702f23bd407c80fb2185021e00b8ef3024607b477c8eff05763c0446c8e67010e0c9c2b382b700f20034100833911b63bf219cc079074e021c193856711b2399c10391251df6005c779812305763c04887820184e609e477e8efb074e081c89241ed8b060c9a043c01b1e26048c15b80171de600bc006808703da362c3488eff1e1a080477c82bb1e020a041a58338810f0c9c09180171de6160c77c82bb040e3c040438efc83db030c06583270ace005c779807901c600c485e845f0242431437c81ec85db3c046b88efa82a7005c77980230052003434d8f0122be0aec77c412380363c4c0068d471a8a22b40a98efd074e00c485f8567217a10d4863801700f2121c6c58123218a4a1c0f6c5831df1048e00b8ef301c6117c2398d8b0245054e00b8ef301c600c40a9827104e609bc77c8f011df642f485f845f0ace380c0f0d12f1059054e014800d0eed0496138802f25f903ce8fb8075856e07f200bc07901c600c40798ef50126436c88b80171e1a09d4140827b04fe3bf47808efb1df20e9c17f806700ea049478290e51e1642ec78388c9081a44ea092d0db002e3c3413f8ef90e1e09ec77d801b04ea3bf43f086e3056e003409990db002e3c3413f8ef904f63bec0d88079003609d477e87e100ce03cc77a82811e020bfc1d380f5222e024c07b80e3005e351c6a282ed024a054c37591610e220b5c3c18411045a3c2c0f084811085049600d90db002e3c3413f8ef904ea3bf43f0827b1df61c3c0d8807903da423c7338067074e445c0798ef501262404357925308160e747838be3211a0492480d0db002e3c3413a828101e609ec77a8f011df60bfc00d8efd04fe3be43f082ed036201e48478e67006200bc8e586e90f06088411681e1217615342b08f071e060d641e583b9007e0df23f0c2071e251c3e86d80171e1a09fc77c806701e63bd413a8efd074e445c0498079006247b48da85798816240203ac0171e1a03dc07a8d471a8a15e200bd0db01ee03d46a38d450fc23bf413880171dfe01d42bf8f0480eb00341a7870f23e23c2200bcdc10dea436c3f08efd04e23be403380f31dea09cc780826f1df60bfc0d89117012601e48359253064e3c142b480172326399c03a89449b8303cc77a90db0fc23bf41398f0104de3bec17f82711df206c403c8031239608842cf8901a1763c1a3f0c7e11df23bfc07a80f7005e0b347c881fc8fc34c0c1d387e11e1610546e041a5874e15a40d289009b83445c03380f31dea024c03c91b5235e488c10b800d1b823c142b480170f0a004c15b83a908be04ca6e0c0f701ea00c46a38d45218529de93f82190ace00fc6e047e180621f842098a771e091f861d3801b1e26445c03380f31dea024c03c91b50062003453b8f050ad24bfc3c283bb056e1f847845117a1b603cc77a80f701ea01e401880230052003405f817d02f63c2c78088a52326223413e8f0d1cce3bf477c8207222e3c1439c83bb1e1211d494b91f0a22f351c6a2847f0afe0a22043c0871dfd443e017822aa1cb11fc14450db804600a400680daa0fb08ac77d506b81ea03cc20a8413081e3c2c7828f0721b6443a7c8cd451a8e00340998f7b8cae4952748c02f03f501e67488259005e07e47488f7b1e1a09b403c4f7b9d220964017931c9d23008c77c800d261d35b60978ef298b70ac487290f884d709ac2338569262d2f8e1038f909203463c77b476f8ede3be438793031df91dbe01f835508260edc2b383a30e8a1adc8d78069091e1dbc77e80e1041201fc77b8d8b22c60b34780917b1d224c4477d476f801a) (ReplayFast.packedGroup 6 0x3c1c8c28d370bb20b02002c6911e1a000478284730af60eca001c0011e0a002c006812f08fe01dc78540018016003400180cb0001000e005800d000a0adc8488075000a01e478091931cce003c01b8ef9040e097400183a70d4200340c08f0b1dfe4c4c8944081856e002c00681192121001603a91931cce003c1d380371df209741038003004e3c3435083b91e0600140408d9b0db50206005800d08be046c6b64005806e3be400191931cce003c103825d03de453435686fd0dee1d1403a83a7004e3c3435083bb1e12002c006807d000a0ea422f812f1de6060478590a7111217ac33e85d280eb002c00680018002226403a40038ad2000a03ac0750816104478380811e1501d600780371df209741d38075000502068c98e6701e60ee4989808081e7003c01b8ef904ba464c7338207074e1ce400140018002000e0138f0c8003000c2b391931cce003c01b8ef91de6097410383a7001a1ce4209807507760004892845f08ce3c2477d8f0b0a56108428b8d710d95000e779800f006e3be412e91931cce081c1d38063004e3c342b4841300ea221c3c387850e96000c08e92c881033c0c1f6841a80f305fc079403781fa09dc77d827f1e1a003c6a38d45006e3c142c188a3217e34dc1b38f070b3e01e4425885903863bfa03ccefb050a464c7338ef7049e082408f4037806e1b6c07e82771df609fc786859f006e104c13e8f01001e0e9c8c98e6700c6048c03c8ef7063602042f580f88247464c73382091dee01e60dc8d66806f464c7338f03077201e407e82771df6003c14280371096272c77b4037a326399c78183b9007e01e407e827f1e1a104c13b8efb012a09f47808259001e048c1048ef71dfe00dc33585371d06106a091c3a72326399c985821880f303f413f8f0d082609dc77d809504fa3c0412c800f074e464c73385670aee07cc0918f07211a3c0c01f8355077201e45eb41239e1a3bec04a82852326399c2cf835900f2288c1dc8f031ace3bdc127811f845e275203cc56708260e9c8c98e6700c6002c0068d471a8a082477b8eff1ace3c0c1dc876f07463c248d78079236a05fc77940fd80de003c1d391931cce018c0068d471a8a46147838097023e3c1407e840b06b208240138ef71dfe3c346dd9163072e0b3416282cf04c2159c2bb8f011de618ac0bf91b5235e0e8c1d4878107760ee422f8f0b1e123c0c989866b0889047e037800d01b600b42c190be81fb01bc0068fd901b63bec0138f0d0b3e20ea071c2610a6e47c41a1829b0bd616e420c83e107a5008e15d9090801f3bf4006800f01c6008c77c40e384e2160c72c40238c02003c6a28d47011a009c786800d00e248e477d8267004636941f080e303620a9c13992bb1e020fc41fe8f071e06103c2cf835707a61d4c3aa91ed0e221bcc4168221063a1752007c0e31a8e351478280270c023c3420e8023001e3f3c1f084132326399c1378efb25760fc41fe8f071e06167c1dc83d3253a0e8a007c35906aa003c78340fb87da107207cd1931cce0eec21085371e1103ce15b91691de5038e0718ef90ace03cc5268f0d0ad23c1469b86011b4a425c156802316a903ce30080e31df2159c07988d71e1a15a478290970b2e34dc6d280230b621022079c0e31df20a742b3800d004e3c342b48f050eee00b485f40e38ace09c45198dc30c020a9c12a85b30b2d03060e281fa81073bcc0bf88a0806f104c7848261074e0eec01b8efb012a020c77c93030e71020e78483bb22c6212c78082cd1de6362c232817f1c0d00de13083a70106370c01b409f87760ef40e04081807a09841d3873901023be4356806f0e1200341308d610e723bec7ec8ef881070eec39c858680f304bc096847108f22a02013c0791dfa009c77f4037a6063be2013c00d2326399c01382071df209fc2be8e58804f0c9478483a70bee009c01b8efb0d5a027c77c827f260100de8c98e670bee002c0068d471a8a123c06080830102362c01b803f007a0ed40978f031dee0b441638561112e21c421040c1877a0eec78180871e09027e005800d229a1b8c15b83b51de60aec780828106961f42013d1931cce17dc0068d45013a09ec4fc807300e200047798f05004e3c246c58465010605447e98f07105e159c846931a810f0d6c40040798bee351c6a282750181008e20e84e10841005e88e8ef4802700b404f8f0708162004782400b8062021c7828579004600a400680db0026002c77c80871e0a005c779807901c603cc786856900123c0413982791dfa3bec98190af0dfa1d146d98ddb0f21038e009800b1df2047c78580871e0a005c77980e3017e0e9c77e815304ea09bc0938f0d1df61b742b481ea81e7004c0058ef9002e3bcc03c80e3050209ec7808efb02fe0aec4a14013810e3c1400b8ef308ca3c2422f811f024a3c2a005c11f1e16021c78280171de60034005845f08ca03f2005c0f3002e3bcc09182711dfa0e9c13e8f0102fe004c77a80fb01f2351c6a28f7b001503ce00b8ef3023e3c2c0438f0501e6117c2328f09024b14b485940f3824609c477e83a7002e3bcc13e8f0102fe09dc77d809500f2038c01780f28247047c785802300522f5208fc11f1df2048c13e90da8247047c77c8123074e3bf413890da82473c040438f0501c6005c77981230fc6460408f8ef90302119c032807923ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c49484a5124524be25984a916252406259814091a323448c591c291b7281c60348d78a7e47aa464c20703d922f674081391e7922b604c824e915730445a548a58052042a450c10f0e96042a44cc031003e044a44bd0bf22dd1bf603c827d0df9222602f85610f51064607081908a07024c268840d0a05217e0d781ad1fe9216606e8de08107020c4934857885a0452421c933134a04045a4483b8556093a419c6270535028e06f80a2905f187430a86230c523942416c4b1158d20265738309132d1f8e31890768fc32e4468443618c7a0d823e8c4931f691f2e31f8fd48f93193c89b4791831624da39ec0d90e791a8626f86a08f0f139490d4089a28a02223c2c0dd24051e0615185c08eef118480b406f80de3f623b7c5af25211d4e0b6812e8e9710b49544743856647fa082c5af02091cfe31f90ea8e7b0cc48e447398636256a38bc2b121f11c3e0ef81e303762212384c05b220d0fd60bc928086bb01641ae83f507251bf630d88328df3060c33f885e8def042408385468deb09f40ff44458a76125422246f386f2129c694415982b24912377d20b20c91bae260827b0da91b9e27a86848dbb16bc4e746a9862a1aa223ec647073e14ec0f4857082b311f40ac84208d9b1f7439d852486230c4491142bf8c8a0afa1f8c5d711a90f5608e86cc82c719bc4e7415988fa2c7c0b18b4502b2106a1d3c5af0546099c94841638dba058c5c4892f13e20f541d1c07b06ee47820b1c6dd02c62de47198e8882c71b740b187d52222162c5c041638cba1b741d1816316650e8e3b183710e062d8a0b1c3a30b5e1c7c3b186dd02b22d147198b790c5e058c5c5866f211228720b1c47d16de19f404789a116c6135c0b190fe82b311f41d1863109ca0e9c1f8815917151b96721837323b91b7623e8b6f096624ba36dc5bf064d111622290de8da318e479746cd863a0abc7b741cb83ea072a358d1e715661172354c2af1be11a8626284568d3716d44e746919b2a19822eac5411a29174e1b985cf80f60f122c3c11d092e3d0a2bcc0af07250fc61f889a1061e19ec2da8a6a8a5b14ec8f545178946491a287c5f71f3d1206624811488fb49140cf8a1c88f30de47bb84459b26153a1f8c9a102b648bc578814716c50e9e1d390c887ab16445bc43ad895636221d3c5af0747493453541bf837e15645ef439d840606b411d80430dcd0e5e32b848886c314fc2e1856e867316ec7388e48864f1bbc2f6431b8636127c4af431b8636128c2578c6e8637254424a895285db32044b68c7312c2128465d42e189ca115210cc45104310b4602e8ea6842f085c7878f10859f150486b42cda5ce26a2160c48901d623720f7c2e903dd0a6e17082e304fa0302147c55d0b2d07be723832f03dd09ee2168d1908aa01741c9803106c20d741ad84830912065455d812d0e7e00844584277855e1f2a135c7c10eae47aa133c1df03c616bc930422388ea46f2110ca8b0a1e319210fc57d218107be1a88aad0d19000e207800283db07b40f78a288433017476a8394842f02847878f8504763e62100c0a104662ff20f9cb1b03e32c441bc8b1283df287c0f68371144107b64048a1e83d7267c5a18101125907868eb8e48838b16ec8fe41c18f921a3a061c73d0d5e0e84061807e834b0c5418e8c4283230bfc1d6417f81ce1b420a9c40d1b01054602d805702e905260788eea82870afc35491ea825f015405b412797322eaa091cb911a19047e31f8d491fa9046e28881970d950466272911281fb0de42a740f987120092079c5b504ad038e1978916815f00c400f810a813f2d1c08089a281072cf408089988103064488e407d917a01f479d813b1d2901f609c81371cfd01e630d862905c101de047859a80eb0a8c1a840718b5e16d420e4037885a3d9a013c5b30ac9008e1b683c719d1005e27391708027183469c400f860e2baa006c4e7015e0e24204400b8c4e186416f4005850245b2001c3571af5000601380011e0a01c48c98e67001e00dc77c8207074e003401180131ae23bec0058567212e3c0c01f80030ea61ac48f6807d01021b8a001c0011e0a002c2b390bf06a600147838f0d001a01c401180131ae23bec2cf80031a8e35141e983e1083a106c2fe90a0801700147838f0d00023c1400680710046004c6b88efb0b3e00dc77c81b10006003c12e91931cce081c00590af0dea1bf48e5929b0dee08842e785eb083a0f841ea8149002d008e0028f07012e0004782800300e2003c01b8ef904ba464c7338207074e003403a912500460bb203ac00f006e3be412e83a7000a3c1c04b91931cce018c00186cd02ba3c3460a871700023c141038a77001a159c85f809f06a6038c78440238006003c01b8ef904ba464c7338207074e002c0068785056e008a009cf01001a05fc0c18ef31e16215c23f90a70a5e1b2c28b400580023c1469b8567000a3c040008f050d76000c00783a7006e3be412e845f00123bcc23e83631a8e3514861800b001a04b41638efe800b00047828363000601c48c98e67001e00dc77c8207074e00346b88efb217a34dc2b3908d215e4064781914d007e1ab45f183bd1e1211dc95b8ef303023c2a001d31500ee3c2c00780371df209741d391931cce081c001800501063c040008f0500e2004c452400580023c14038800d0d223c340028f0b081a) (ReplayFast.packedGroup 6 0x18c44d08bb485ab18a416a848c9a5f094450f82529a03479c0424cfd8252042a675d2a708ad329625792d2991b18d464648578e9612fc1c98856991312dc644497b92f633ac25a897292f7126c4bd4ca3832e036a650c4fb223d1c9e28587268bbb177406d4c9f861a2c123a1c74324d5325e19680da900710cc4014c95815a0e4a647c80f164512062168480986712fc42b448190e212fc240480f901e23aa503d1bd1f59203e6198a0717ca44243e99073191e203c5704c8f977e18d45de8c8d89e6439a407c31d1632203c58b4be583de2c925d3c11d09f63732503d21f1631236e0cf88ec89b716ec13b431589d2136a0d2c315174e0c540d28be4862b236c18a8a071791322e31884df0cde1fca472c1c9045107be570834711ca2b840f7866f0dba3cca365c6cb0b31085610a91fc93632f5412748e591ca26c261dc5e30d1926c661d8f331361320e216880298ff19e412b47278e4e1a2a63dc1970a2531d60c3813298e306641a58cf901b531ae0e88b1a987731ac33789b303de139c61d8775214e31946aa495f869a257a637c19f083131ae0f789b3187606642738631116a319442080db19f2164a632c84115151436286868e98c7036c5458cf89883302c0ba4c3b9866106261cd0b30d1d2f3622d8bcd158130ce0cf89b2983f19243938f9e982726441878a5a94ef04747db486990d229da393c8690e4d1c26434870892bf21a44af46f790d21bda5e7c869179d052643481488a8f21a42a3480390d2200a110c869044100164348004976b21a45da4c0390d233f2545c869151528fe4348a3e952f21a454b4bff90d249ca06bc86901ad2fee4348c648f6321a43d84bf790d238f2446c86911192fd64348c9497ab21a46094bbb90d2318a550c86917a92a6643490ee81b721a406d403590d200d24d0c86920d91e863d091ea92eb1eac3d043c98b6a0f224a5c101123d238643486490a16351245fd2e915f122e616590aa916b16d486447758b6a1f923adc4af1ac11bce174832f11aa17e41a845a18cde39ac306860101e638740dd855184564a7c13c868c89b702cc6748175078e136a0f7c1ef088b2b841a3c30714b507be1a3862d03de19bc73588ea868f2c4c59189b315c20c244c8819f1d822c62199c5b50166095213bc6a50aa217ba0f7cb11162621a413b8d7b068e192422283330de622e40f7886906661bcc45c8379177a163c64785a1084a088463f46f386f2360451186f3178a0ba4885832f091e01d48ec81d115311bce21385a10b1e3292222cc8d17fe328421383cb0de613b43ad853f088a39944708bc08eb7163c64f46f39ca6391c64f8bc1088b14fc222434797ea0d1c6a34445855e19143ad89750f5a469a1a3c27716360ccc6a48d81068d0cce5fd8d81180509de5888d7b088a1dd413b85990bae23541998c9118e2324c6358bbd0a7a0abc31d86f3103a322c212923f18fd0cce4348e5309da175c46a833318ee22d463d8bbb079614f4157863b12ea10ac1108c6e866721a43658331066619446b888bf01b5168629d82af0c8a207213bcc8d18ea328c2138ca1079609dc64f85d71ca6235455084ed178213543bc87d720dd09de2138ca30a7e18dc2d085b711aa2a845e082771a0116861e58e650b4213b43d68e470eb60abc5e04775888a35242228d7b17ee30cc4a58e5309da0c143ba8c3c92970de41828c41187a30ec4d08c1f129635b45fcc3cb1a5d2fde61c84449543328c6c38495192e1e8c64144459af62ffc5fb8bfb180a0de42138c030796111460085d71ca62a84276870321ee1352222c379088a2fe43298d709af72c4458b8d7b163605645898d8186f20f2c3ba91cd1a5d35ee5888d7b162535c61e583791ae135ee58b859316360de43288f9b02b135c63ba8d091a5d35b62db87a29acf00bc8f44d61a0ae3a22550cbf7154212543d18bf897032e043b34d458e4e1e8a5facd4517e935261828c349a8f30cc5fb4d45860a30c2619c305186530e61828c389a730e342c2845a98db31ec6368ca29a530e041704d2190d202cc079829f09d228fc0ba456d8a7e15b2686d047200e15a48274d0b8a3a17b4684c4ed1c5d338e7f78eef040a404a65dc2031a411a16320831d0d0931ce0f4872098cf3d4473e82051e9531261458f28982b18c426f90c898230a147944c07a4023da25f1ce8f04063a325ebc13b02723ce25d5ce6914f604e410b4b8b8b66273a5c4c62f0b664282079c0b301e502fe05f807e970314ec6ea4b798c9619b25b7c53b23412d8e24a90de968b082475c4b3384f220ba2a9c53b0aa516f62de85ec9583139c22e422184422a2c5604b1f894e297a4ead17513aa2d72578c4df086d2afe42a8020955b08bc78e4a9d957e0a1c633400387c2000a540c4df08b929de836845a94d711942319032948b01a420991b086ff10ec024837e946719c492782528e4f001434745538e4e1ca43968553078208142b84a298cc21f543d58691045e168a510c40517d5287e02b81e2934b0c244d2426388a2043a10ec1b104c608724fcc52b083127c623183f493ab2dd427d8b4e9397338c68549a18c6e3a4a4b6d06f20ea3b8204fc09f12612586736800092bf1a34556868e92b702cc2da915692a7124c8708faf077d251629d8e4292870cd467c49379ece189468a492f926e24bc8e78b3e926f)) (q (ReplayFast.packedGroup 6 0x3ac247ac53d1b323b043e748bf8a7e170c8f548a99152036a30ec61d253e2ccc346481d8a7a207218fc5b11ea90bbe18e8daa827f04fc18f894c827f04fc1778918827f04fc17784b7158d0bbe17788488d53259c4ac431191f2125447d42ef86220bbc47b4311827e12dc45f82ef827e19741778311063e4b5431d86610fa641cc32e86310a2e1aa449585b31c663aa44988ddb12691aa633087d50f561c7c247853d1b32420c1b681cd158230cc08a8c0921ea2494217892707b2248495283cb08c63eaa28bd18912510c7e09f84b713650c4697a813f095e2bf409f84b5096e197431d8631062216cc61b8ea91c66198431d87d320e630fc0d28d3d18850c4609f84b7101d07ce19d8e1e827f04fc0ac414189d2388a09fc13f02820c145614141958a04fe09f831111ed04fe09f8901062207cc0d481410c76197c3ed86a50cba0bcc6c78291061a17bc2db85170f4624fa0a0c1f3062204fc0d4863b0cbe1f4c881830d127e0b4c662413f862218ec32f87dd0dc219740d4813f0c76197c3ee86e113be263c57e8af90202050209fc2f313be2be403d86a915fe047409f431183e618ec32f87db0d4a19741798311063e26d454488f5055a2adc14885ef205216dc4b6865d09961e8c8784ab7a2e623d64da8a8912da0c7c27188f50c5e16cc864883917cd2a9e1438aa6951326d40f98e6c936b212418f88f50c5e16cc75489b50c76197c3ed86a523322c3a4dac1f3161521961458a88863f0c4447a81f31092197418f432181e635dc199431f8c5e0bcc2678e2b1cd61062188c311120220e455b431183e623d44b484e702be18ec32f87db0d4a26d4424886510ce18bc11685b321922c3c2de8dab24820c7c190831d05260c424dac62f22e616cc8cc90c9143524060f9896891eb07cc21fc65d0b3907ce480843f03e51aa643884bf23ce3b5a21fc9b50cba0bcc21f86a911ea363c186863b0cbe1f6c39685171bf2162c4cf4df98a7e47ac6fc85b70f46269a28bc65d0996145c4cb443f8c76197c3ea8763131e24743548afd087e2c02354c5ab0d5138069628026936b18ec32f87dd0e7626d418685251335363e186897c920307cc32e89011b17138c7114abd8212041c6014901909207cc32e82f31c6624046c58ab7099e463c55e49018cba07cc71982f31b16133c8c7858b109624044ef4d8b8b5618bc047866f0b422a6c3d28104957b162c42589018c022ac2354c4df141a1aa47754817875616620f9c1f31b723bd2354cab3010907ce77a86a903e6240431d865f0faa1e5418688171c962642480c63b0cbe1f543ca8e4906da30cc0d441f39092240431d81f292031aa431d865f0faa1e54724836d1dea1eac2168c3317da212407f8e01060a2af46c589011242496c48f49018fba1b844808ae09b172c6492d8b2c957b278c92d89e08d533bd455e8ef50c76197c3e991031b1e362c35481f38cbe1f543ca8e490f56380474a81f29b1f18ec32f87d50f2a39241b6865d05e6363c77b88488d533a443548a57242a277277bc4e70b5e3baa6c7cef50c76197c3e990730cba0bcc182884922563a9c5738d8f1252443449a4d8f823a363c36e4ef5936a399c31d865f0faa1e5477a87ab0a7a1f3c72481cd06da302492e8afa9deb2c143e78ef393be074452c4eeb941a188404291e708b53a4e82e80f29c03380429e8e931d8307341b68c088a2f31d428b4ea78cde1b72662c997131e23cc354898c84d3037413449778a8225da16ac61d05a91c9e32987268f0f10bc3c3404d809a46e2478c16f089e043a362c671009f095c3628254809b006c0ad8673009a013c62041438c8a050a375c64d0dd5190e2c58cc484d301144784201850a08020bfc13b02fd0026134800884cb038493441b784ca06da2b6c6430ad93a5629e8e490f9e496c955836d039a30245934e91860a246a604c33324ae33a249fc98f134625b44d348f791ee23d6186830511e923de47b8309127d25064a0849524e125064a084a318113a262d78a0c9d071c8c26d87da92d712ac25b896a9cfb07347004967895612dc4b34e4380620eac7214a5f94be0c1c5724e71863a2b9a18ac36d062939b61828af29ccf36e458247cb8b761f2a4b6c5bb12d938f605083ea9bf3170c4b64cdb826243d42188814930f38f44c383071319327e1878a68933b327c4ce49cb99b6272a253c4a71681361e7918b06974716bc6c38780973f2e7c5d14d6d884e37e25d8cd6d12f9258e5d889629ccb4a5457b4e5995860c1c52a4e538062390e21988dc95db2bb41838a6690930c2c4248a588df3105437c4e3d861e0c2452b4e339e5a023a717cd8704a1388e711808e9c230bc48c780849c1f0f2c58b4e078b6a285a701ca6d1be30c1c5794c838c62320a6f0c8050681376e18c8d3c9bab1c0c5b24dcd870a2ffa6c4cdc31b110cde19b80da9b8310d40ed4335866a176c7e14d45870a3512664ca69060e2bba64dcc9b199212d44b34dbb966a05641e58b649b6703641534d899b1207ea6a2c541071a35126d2c1db0215366e6a380209b2b065c28a4d8b95fe0c145734d8984e209420edc65b03b5361e7c582529b030e3460149778a86225a286c655066e14324b1c977094e258a6bdc42d0919272e4e58cf49ae3277418389c29adb0c2418789c69a9318c4315867308ad351e06780889a8b) (q (ReplayFast.packedGroup 6 0x197459a8b27165626f43818b3106da190a608c65f0faa1d8c3a685b30cba3d541b68c11193f37545a34c7d8b663d548cb836d1c7a22ba58fc1590c3218ec5328bcb1c0626f4664865111ae19843ed87dd1e521a9439d828b163e342a5e5c1590cc21f6c7018e650d4a4662532c13f033e02924b6ca5d060e2b8a396ca63060e2ba230cc0a50cba38cc2d580a5027e18bc32e86190ede023c33787a48c3319740528d8b11da162c32e80a51b1616ac532863b0cbe1f543ed87dd0ec61cb439d896d0aca14e430c85a5199247ac2db919f0d15169659f8b2d16320dc42d2496d8c76197c3ee873b0fa6440c3ed872d0faa1d8c3a68a6502b20db467d85a51992147427691e312da2ba2532c159152a1f6c7328cc90e5a22fa46bc00f14c912565e58add0cbe0fa66c89198814b0fa466b80a515362e744f284951329029605283e913b6335c54d8b9d19e612563b78b9b0929029631d8b9d19ae0fa454d80a512aa197c3ea874d130e1dbc0508b9b092a278c8c389e0892b0a8c2c581fd0cba33e2052ccd707d22a6c052899312fa162c4cf81e90c762e740ac84950cbe1f543ed87630e5a235c1b089910b6e269c1b890e10f46265a052ccd70c760fa454d8b9d092a197c3ea8763014a278c4f0837118f902961f485ab0c5e029433790a09333319434640a5973a0fa466b8a9b092a162c0fe865d014a0a8c3b78b9b19f1029631d865f0fb61cb40ac865d0176029445f8c9e814b2ce45388b87014a07a41788f20892b05642c584ab092a278458e8b1503d2266459287231f8e0d82630d2c50edd26663d185db133208ac3c0499998ca245a1f4c3e915b2335c1f48b470c76335c1f48b350d522c8432f83710faa1d8c04f844291f72dc447d8b2087d3335c4cc8acb13162b240ac8de1159e109c1e58c6107d22b52630c541004e2b1c1b684ab18c137e633087d50e9a37e24cccdfd02b218ec33087d50e9a3894713899313220dc44cc4e27861e0c2432e8f550b66295a712cdfd02b218ec33087d50e9a0db471289931333478c4cc4e2586da198466b87d50ec6389458884ab19f53896330830f0faa0c243a68df914ad29a633087d50e9a2cc46fc8a689bfb335c31d86610faa1d3459389951bf316cc6084de1861e2952479c91b061223ca6edc98b06122b0a69cc97d0612277267dcb270e062caa4dccad915922b540ac89b9159d33ce7f08a548a9f2fac3a9854e9823304432e8d3899af335c5ce89870cba33ec6794d3984ae02848df83ea99f71dbc3c082a30f8645ec67cc2f12149335e66b82a91b6227aa679ccd70831339652d84b114c933665b891bb14c933467f58ed7041240a2132c23b04c9304e6688c1299af137c31789870b6635047b986210c3e34e4013908f17d617343638256895f2e7c257899499a72dc42588b2099a312dc5cfc90b061e23ca42ccb2d09622c4235ec6bd10b1069609381a5073e2e7a63ec70313d131e632d862b09120b2c010496797d622ba354c6a912ce12bc63c496b92d631f4257895c999f16ac2cd48239fee3f6c1028ec48133026444f8a7b104520ee04e809901a620ea442cf8b1109233e33788ce863f0e0c18f4a41837a2902666c71f0f56466c17d9084937314fc4dc4cb78cde07242a84bef866233e24ddc2af17dd26e62dc83cb1ce50a7e2d7829f04f238bc20082528da31b444dc842b137525d6712897523e525b629f896d057d26f676f8fc723e51e8629e8f150f411b462138425137913be27786d092f33394251897899670d2c61c495b89d2256a2f8d1b30be131ee08e8fa698db28c463646d39f3e31ec87d41c184460702062c0c50da61a320a4c035029203ac2434cb18e0632c25f4c9611e910a0e1418072872b00b41ca87f48fd7417c2e18f150fd52f4e26f811519d61ed25d4c217026a39a20c6c48f03192e66098807c97232e446688cce824f2f4c093831d17322fa25c8ccd919a6335a518ca31172233325cbcba9062e0c645cb4b9186e20ddc65b4a3186e60ddc65947df8fbe33ea36dc63d0db51f869148d950919048e5c881230fc213bc67949a993521222517ca3109e628ba6d4c427216d151e32b85470b11363e8698f3111b9200e606880300692a966828e9a922b39dc1018e78921f243c55284ad122935de01883949a13115433c8564998f3ef409a8f80998b139c274838e997b08ac1294813a3f21402406c813101932be80381391f1d2d1675b83b71d69227e5a2889f1d5e081c7f14b459ffa2d147e84cad80ba0e52653cfef206a08247774c07994e081c6034ca79eb204d47c94c85a142068a63bc33101b5310e75c900f0772404261fc0d903450a061408de09807389c3e74ab7807600e4000481390262ada193c5bb064d2f9e1c38418976b16c450b4b33a15646f434749ff93fe04745164afd8df61d8255bcca7195d2a268e285f2936b07d495a498f84ea178a4b6c3131bfa47aa4acc959190a31dc2488c9892b325646d4849319c9256665e8cc692a70ddc8ea8caa929b38d46849086901b2034656493f86e2254a135c26b0bd921a660180d7116115ae7e38660854315ac75f838709ca16c4150915700ae21a497080b4920335942a38bb491f712c429290e320e1181e26390068a9f1594312845888831e543b1854f0c0e110218ad0ff0e0603fc18a48f9813a026412a48f78f86) (ReplayFast.packedGroup 6 0x1f543ca815924b62c921d6c19f00c207160e289a6839f204c28441c586122bda071c979093612d44b7406180c2035e005843e80c3035c0718061033e12540ac40618e461f4c83987db0d4a1f543d587950c6a08b41d681590f9e125425789e310da264c5968b35039e0c2490c81c522a213dc03044af8f2a056492d91991641125639187d50f561e543c08213185612545968b2b10b2323224ad25b1c1d0ec65778309133d018627c829300c10eb639187db0d4a0eb40ac91991ab10eb62d782a30f021dbc5cd83ad141a493c28484ff0a02080c69c43ad83ae34d41d688ea83af264c1848ae281c7035c00587230fb61a9459781d701c605648cc8b7b0ede1b743e18b5f250a0f2c2e641d780162cbc39187db0e522d040eb896313da24ac58d82d586e2173a0ebc19f01c7002c5d040d79cca035c0718d710e461f540eac795104e0562071ca5d13861c8c3ed87291216296c25b85d281af002c57640c7860e2bda04dc2f106a1010e32e8598804f07fc13e83508017197404d8043001612542a080270b1620ec0638d97070a035c32c854105ea2acc04289b51a89031e0058541092a009c2d9858b0086026c8cb8659009e016428f839104a20d6c1558a4d03ee162203bc85b108a0c5c423403d8b060b52005cb1f013601dc32a866f0762075c021862f0cba16ac19a84950dba2a6c6c4803d0aca0bd4071800b032622a201ec66f0dba23b433786dd153608b42d58655056e15346c484cf15660bd476b8c1d1fd6401c01e855110be407c0ea80c70dc51256021884887632c7c47d81d680ef075c32e807685530c1457d40e385ea038a115c22b0946127c4ae422b991225ca0ebc0431739072e0fa82e682e7189455e8bec81c7189430f88328087026c32e8043091e125433780e3033e23b40b9915b09ce063468c81070719038e04d849511aa010c247865d01c6075c476822b131e15040e5802717d62acc15441cb91aa263c2a08e470caa19bc6e38db3018a072c2898d45085a34220ebc0e30086123c32e83b10b1616ac3c0876f0a9e075a071c09b092a19bc021862f0cba038c1d885b31a821ce224ac4af0cba1252257c4af0762197415185b31eaa2fac04d871b008612bc1d882a3050a1aa44ab915112d5076e216838503b60e361c6838510d112be32e822b092b023c20e422b845612541d8cc13008508ae021865d11b608ac2d9825704a2010c32e88ed07622fac7aa43b18b663dcc54d8d0500422e22115c0430cba236c2578043813608ac30c804311aa18bc1d8866f09c617fa38dc5b31eaa2acc154859a8de3139c00d810918811866021822b0c32139c31791930de216cc33d8f730e3300841a480848c331974115808f00860a1437885b31eaa0db48cb819f115e028430c815919aa2ce45ba8b69233a2c9230cd1090faa1d343b1861914251bc632e822b011e010c1428e031cca186692081588457010c04d86190a82261c0138beb156608ac154c5b304aa150401386590c5e22bc7b980cf05520722115c9870b6618642a0802700862fac12a829d232e08aa30cc0430cba261c151859a8a3f19648cb839106b6493c94f85888087147c021858b18dd147e0218541130e16cc12b8beb004d072e15881ca817b200c01a862907561232021c65d008602f4719859a817b010c05e8495883616cc12b862f1a82187c70040bd8cba02f42cd4099885a34646758098817b106c02185ab0a3e464c4658a0c813302bc6d240438cba02f402180990b66095c2d9862f2326133c2f487a484b71f6c3528c491c05026605e80430136197426784191536023c11483351c8e07ec0c580db232602620e9d25f0e320b72021c0bd0cba010c2cd85b303a609420ebc59b03a72a6c086cc3f0455010e32e859b0cba02f42678a9b04520d0c2f580bb021e153453d92f700023d3c7b08f69008606bc12d80df05321c6c37881d6817b197466780bd0c5e159430f90a0817b2c7c32e8d8b0b56465c4b380bd021a12548cb8ab304520d0c32e84cb03a5125604d865d01c6023c5f5876f0cba026c0718449811e261a0e9ca7b25ee3da47438f4f03a63d82154c4490cf502961978655179d026e052862f0cba0aa404d84e7027e38cc30c85b32192067c56b849515b1190e4749198892b12544168ad081370aa4052865d027e1cf430c809b137219bc2d9862f0ca2190c8cb9191115e02b41c8409b8552299432e809b05521cf456b849515b11cf653280a5027e197454d86190e7a1e0230cce5905530294317865d0c3229945e585b3141e139c71990c9055227ca507c0a5027e2f2c53286190c76283c33087d50e9a17ac32e8c7d13c50aa631d86610fb61a941544a0f8b6618bc50790c913e605c43b74a0f8cba023c5074a1399360fac5344a0f946a293c5298a2b148636f452342a9941e05644fb82a905dd283e5079199142531260ac92b9199130466cb8dcc979718646b84b1f8cba166a534ccb1196926f60cf813e8e7b023c39e822a91f719746c546198c76029431781590c322c7c27389bd0b66432433087db0d4a23ec59a9199167123ee31d8619014a04fc4de819f1bf223ea4dec6190c7629944de8cd3189233924dec63b0c3229945e581591c0626f432f87dd0e761f6c3528cd92376342c3288a68963f056430c80a5027e18ec58f819f12aa197c3ea87631822)))) (q (q (ReplayFast.packedGroup 6 0x19744078e110cba0c7c00549a18c5e19bc89a4197832e33724bdc66d0c96165a4a1c4e70dd5210617480a48beb354c10185ee8863073403042bf863a0afa0e5c5f50c36163c21881a91f6213143368a81083a036c1c490b50312268417586290c36072a371c4a1247510c62738431188117d68ae80d109be282c0d0450d8a1a250c06d422b845630cc4b545d98cc21c8c31b8ca8873b2adc03f433f95a22b2c4ab8acc844716ac8c78ab30ac907d60d6839d04064b2a0c9c6490446064c6aa410785de196400640e380be0164027400d801a16bc08384e70c62038c33287d50f2a07d41b68bc708b507d6724815881c73a9c2d784e70c62123c9138ac11a3218841b6896512f64ab4071400d801a15340ef80611091041e0fa844b0c620bbc32e854d001a041c17a8d0124f1041e0838631135e176437141f5801a0bbc273854d0cba210422a862103ea018436e81de83eb139c22a842f085a1884084863105ea1ca40fa81f717fe03448ae8e5b12ca0cfc3c885f490830bbc4d2865d0a9a003442089af821201846e9871103c61bdc0fa8589217a215c20d49a58c620bbc0838447001a153432e85d90dc6210617a84e70c62479c91046e380c2374c3718711192e4a2a006c00d0cba159c2a688410b5a273a420ccff211e105c1f0815f0bee180434b850910820f1c8468687217647bc36180170b8a10a41a9841308be01145ed83a8908300846a380b303be232a006c42f085a18a431085ad09ce18c42a6930d217600344d289a10fea112c6e98d211081269631882ef0bee316a3efc7df139633ba24dc49b1e69263e1b985ed10c615524abc491023f13d408f41c18c5e255a0c9c1930381260e8b3913d08ce10447f681b4929f359c0de47df93961f7a489c98320690fbe1f78cc0921b253c489890c930729ac7d284611f4125e60c4818b1aa920a609d882902723cda4b9c0d90555244e1488287122525be7f790350406404a4a7c28b050e253a4b3c9af13f524267b08ec3026a3e72432c865139a28541468a3c90cb24244328c4c917b35cc45e813b026e3a5a436c86d02e925868bd88c7049d257e00d8d7692af16c483d491184e643ea484c291154d01e637a90c121f501ce06d8073031201e2481c64f0cd9074e32a832f03a6391a394c61b0e5123f68018411201123ee31c8f5691d3242447e828d1205236e2ef8696919f10cc28a848c915b2f5412b48a98b6615140ec85648dfb18946cb89a0867f1bf419f486d830a069a42fc62d0cde39aa42dc63f20be0bf47df485989e62112423c4f5108b14746a18e6e906716fc87441739b0205ca416c55702e51d9e4c183091421008e19c80231ce5154e65585530ecd074653681d113e5209e4f481d114c5204e5178a36800300044b0823b1eb9200e8fd890a8e8702bc3c3473d898a442a394c6250c521d0a341c377164d07862dd81e10d051bbe1b986ef12891c6e41b839308b11c264d28af48de329bc1838af48dcf2f54129456da57246942b6451783924b8a25ac1471809102628b84b523050eb65c18158849316d41248618872b0ddc1b98c44869b00641ca433f867e01e204ec09d11590bbe009813e83af133c4768e288027075c32e854d075a0bbc009859d01660a8c3b78e1d03761bc40f1401385de075c1d684e90cba0d340cf86e70b5a1f8c009908b19fe1024847808506964aba204c5ad09d200940b683db0812005c84a90d31af51b9e0eb85e7833e10821a6c1d7033e210432e8c65069a194c4af809a869b0bbc1d681d70c622104632834d09d2233c2a685e6869b32cc5e742ef85de075c1d684e90cba06646f482f1069a004c63b8bce869b0eb432e854d0b5a1672177c1d7075a13a417780b30dce0d348a48e1d01e639ac60c81bb02a22eb2373c2ef0cba153417880750b391b8e388870885df1c6c0ac89550e52399470186e30dce0bbc72c47298e3625541d685ad03ae1c6c274865d05e2133c7158cde81af035c726471b89b6105c1d647118066379237cc54d0b39136e2a6843e875b0eb40eb421d8e2208720ebcb9d03ae1be4272863109b6261c2da90c903891be650e854d1bb634d431d86f9255607ba37cc1c509b728744c387230fb6075c2da84db1ab21c8c3ea8795143a1f3c0e6898703ae1eac2a68781042630ac1e3880f1c9634d43f18bf700411b9e39187db0d4a466454146e38e461f543ca81590a7a1f3c70186350b7628a2365c2f100e9075e2a681d70d960c2430c81cd0dc6420c29e81588dc718ec56146cb931618ec30c81cd0cc21f543ca855506e6203a354c12f009d18765d98f248c3301845ce45ff994a24422e9ca61061e265a2e7cbf7136115e622b8ceb0af211520e3c1c70c390b8e0188dc0843710bc69440d58cde4254010821b011248443b440cda1a600843378d95032e146413980d50692188c066861706820b8c70286010b06166a281c17d0a05165613686f88a9f0a8c5d1451f8c7e1b9a27cc15f0105035e1dc8e4080c3018406b44af8cba1652030c061095e13e419a851f033222a228fc061095e13e446a884103322fea27cc0610cba13e4151888b1516026a27cc061095e3194420865d0136066454c44af895e035a27bc30912f912be4c3865d001601844458a8b0d9512560a38af2875b067c20d406180c2002c5bf8b39075a2dd449a84b50cca) (q (ReplayFast.packedGroup 6 0x14e02980dd0b95014e0299007029b14dc01f405382be014c7c7814d091e011401f8039077a048413483e1200a14bc1ed87b30cb649f486a8482829b1d74758405382ee117c232900302ca3f1401f819f008a057c01c835101521ae4029882b02990d461f1835082ef00fc022815f02ee1d0435f81530152400c1f083e321aa40120bbc039218a0fd40b28fc482a71ddc297900882431e1406e88ee822303ac9784011a27a459c1d08011024100fe35e81530706132422f81112002479c758803f072200e46ee8ddf0d82400c0bb86ad227a3f4c80283ef083505de01c8ddf02ed1b068f38421120a163c2c88601214a1c4485f46bd82a6479c1c881111c2e10842c78ed5217d181e1f0841a87230e0c0a984ce8707401c0a988ed1b92401c0a982ec82230e0c0a9811087070e448018153007203ac07690dd1f1e3f141c1845f07ea431430390070b961acc01c83bb0f0a0ffc79046078706054c4af84cf1bba377c326855724c90e0e0a980eb1f1e0e44801805d07061324803438388ca2c541dd8382872301740a98ddd1bbe1ea41c892ef01de425c2a08c0d24ca192c03586068723054c02e87a906b60e442d88ddd1bbe42222e8c05d211d17360c581a28b97479c7584569807214444df900882a7054c20d45519f9600e475886011ff24294269c23b0d790a661dd81b084970eec23281b1a5a21e120a9c4e502a505de3c2807f1e4203841258ff882a737746ef90fc8073377c8c98eb102ee401c657813b030e3d4c1ed8039034e442c476841b0fc6108201ccddf02ee464c7588caf200e04ec7a987b307b6196c0c380eb11423774850823302be2aa429790091f8a054c790803901ba3b540889001036240141f783d8846714d42978c33085a0ff4241841d1bce2f4a0bbc53702ee068c6ee8ddf23263ac40c38f8f026a3d4c47890fc82ef14dc210815f02a63c848c98eb10072037403180910bd60c94300900b1ff2098411980a70d721b0438e8299068647c43c8817725e64022119c22d046608ec7f98a7f1f9512d626784e717990f76087810b01e211520a9c3dd0806054c0b8836887bb0f740a981711bba377c214c7f308310f760a9816d1ea614dc803813b11ed054e3e18eb102a6068c29b9007195e04ec1c58f5282a71f0c7588063258a40046ef8177030a062c0c481871f8a40247ff8f8f012604d47a9824b0ea63fe41f083f301c2097c8028357081a1c340a9438b80aa49621c1d08f1d610da66ee8ddf0cf50d4635d9004863f20947e2430188ea3e3a011c53d00450ae6317913484e7450c1a842438cd640c211fc979034d087609a86bc83cb0704051c67302820f8411681e5249e08740ec823f0ac2090c682929f16aa314c1e390d3231e1b0c8d585c5245614242148697082601142e580a2843b188c30f86170c4216cc15c8ab307fe095c1f680ce83cb187c1c581410b66079412a83ff1ac50796339861f0c2e05042d985610fea0c040f2825316aa18040a290d3231e1a5c2e480db22be48ac28282730a0216241ee856905fe308a0f2c5610cde05041f0822d246e1a1c8c790950042171491585050b9a1a4c907885506ae054c0f285010eaa167c10e430186020624696430181b216cc1298601231e428c0424141816613a40a083010062007c1c18ce90a6e0da47e48c408603050405985b30c5e428417dd1492515050621085910281071e2c8808e8377109c8ed4195955e19ea062d24f066a071c7238551018a0b9c0ca81bb17aa1dba15dc63f0b76450215cc62f0aca19c431542818ac20e3a13fc483090a10d41da42239322252c58941b186ae0f8c0a99081015105ee24b84911251057631b8b6f1f29022625b8be480cf2ea4000c00117d1001600e92828007007c01680330cde423c0bd82230a02019c01085cd019e0cec68285051d3606c438886ab000a08b428286730d2e17442b085910e261714711815d0006153a033c50100ce17ac33783c70d861a1c21486010bee024428480890d2e47bc1ee85690b2a425434942238bd619bc92781fd1ade1b640fc85050ace0f74010850901b209fc04a83c7250a47bc34b86c3082e01a428a85950d2505ee00f908f010a088c00f908f0cde00c4019817b0bbe0a042bd80210b922a5c2e283b7064a17a20bdc01f211e05ec111866f05f6187c30b801f006200cc1e390d3152e1b0c2c485c5076e1e5c2f4417b803e423c0188033249e1b646b781f90a0a142415c83dd0042036413f91ef078e2a5c88e92850d2e1b0c2e283df07c201a420992cf02f6234c2144223803e423c3378353006200cc11182bb249e07f410f86d91ade07e42c18505232a159c34b8509157e03642e4809523de447452283df212a275a15dc66f006200cc280830105024a7c40283dd0a0a44741ef82ff076a2e5415d84fc8603021430f86170cde1a5c406858906c60bee543802084470c7c00f908f0cde00c40198223191e163c0fe8501096a0bec5e089fd178a2f245e185c30c7a1a5c2fc92a3253e142488e850504060f7c1808d4b1806134c5de42fb803e423c01981fd0a0212d43378031101e32a418e83dd1a0a44c428282fb07bd203e25a866f03d2288c51285c3063a2ebc88c83dc896b2e5450481e91801088e33985911926388c4db84b504450c7e339865d101e0c7c71192c70447187c111922a863f) (ReplayFast.packedGroup 6 0x400402990051bba377c1f083e301723c8200ac0110196464c00a841b029e107200acddf1bba004402c8f2117e600fc1f083fd00d23e3c4a38015111201fc850842080ff464c2a840699bbe377400880591e42014c80280872016103c034811b201101a68c98eb101ba00fc7a9803b0072060407792931f8a1b5c0b091de80b30ffc02c80b8802b3d94438841a8023464c6ee8ddf1d62005470b814d1bbe37740088eb1002a385c80183bb200e14dc0348f2102be10642fe8601139e0a0408840698a6e05c41ff8428802b00fc7a9803b0022057c00a8053200a400c1ac80390362030c790860f02ce3f1407381028023004403485370a5e14d4804807f030e014c802803f1ea604cc3b98d191f8a1344041407f80d214dc0088ddd1bbe01fc034852f0022061c0d0803f0a6e14d47a98d1917b2206c195893c80d342c400840158022061c00a81a300d2005422f8011030e37746ef813300ff1ca401f8815200e061c7a98039034204cc113910b1f8a210c1888cb9028e2502034c0150022061c3db401588be00440c38069026614dc00a81a680d3401c22f8011030e00fc6ee8ddf02661ca448192270e710126803803f244e0bb200ac1d30ad100468c98f8f2006014c802803f1ea600e4758803b017e004403f8fd2802302fc024803f1ea63ac401d80111f1e0394029900520060d642058069012e00e41dd9007064a402c08d9009030206d400a86d70dbe06ac94d874507a60ea470985c71ad6038406e8ff91e4209048aa411b9bba377c07890cb214d02fe7c7900308be119c1bd9008809300fc7a98eb11f1e039402990052006102c01c90011c2e054c024900908be0dea008c03f1ea63e3c0728053200a400c205803907c2004480083e31e421f0c70b815301e24022024c049113601fe3a08745218a1adc05f929280233e3c1f09003002201fc79040f18a5e106a03fc0f100a6401401c86a30496401a008cf8f07c2014c8029003081600fc7a980391bba377c962816702e23f140bc811b1ff22acc758803b01c200448038537085100461dd846500fe0044356411ba58a01643e287a481e32acc75840b98172106c4b280b68173100c03880b881db18042fb81768197117c5f940a988e614ac08d84208143163c263405380a6028479083f30d4502868c980ed08be02840488053007e3d4c01c8eb101ba02a40b08fc501960d8c2398477147e40247c7825901ca06046b584151002402a065ceb108be03c48008053007e3d4c01c90031c2e0e74356913d22ce226c06588fd25260c02054ceb101ba00fc7a980f12002012402980390a6e02a470b8607024102a6076803f1ea603c4800804900a61a8c23983e1201202a45d9811281db03c48c980ed0d76385a076c03f01e23d4c0928fc502c2464c7589001009200e409083e101d904960488053007e3d4c01c82271f1e03940929009030228fc12c86bb200623f42338d6b01ba464c7584153836a119c36f8745113503c60788053a50a014c79083f907ee0da2029d1931d6200e480390d320060eec3c286b30dda1abc37486ad227a0f1c0299009007e3d4c846837b2002117c21d83551fbe0e9425d837f08260572029ceb101ba4014029841b1bba377c1f740539d62014c0a780fa80a7146c803803f1ea600ec01c9001077a10ec03f86ad0d6644f4376877700a612e20a7ceb1029e3f2c01c85eb0c02105c2fb8ff9214a402c070826106521ad438e91c3052e3c841168a26829f37746ef8561029e17f4097867a829f158429b897b0b3905361fd88c4825f0fec20d84df071d046e6ad811b0a25044e01f8f530072117c23b92db1f1d04467588fcb00723fe485287fa81e30fb435140ef812200fc7a9803901ca06046b58259147d03b601f8f531f8a058475880dd200205fc351900680a7400c22f86ba807f03c40778053007e03b480190bd1866043a078c0ed200603bc0a68053007e0d9408a889881db03bc800814d200e014c01f851b00720edc076843909be115407881111f1e119490b877122ce260c1fa831f2011044601f80ed01de30cc3d940ed80a6044c79080ed02223e3a076c14d200e03bc80083b708ca2c540a6811701da014c0898f21224616d41cc803f1bba377c84d84848227053480380ef20020edc1cc803f02263e3c2328b150a5e1212076c053025e3c841cc803f02263e3c076852f11f9044e0a6900701de40041db8053007e00e44038eb10f0a1ab489e815281db014c0a6900701de40041db803f0a3600e4232889b0e82431437683f5097a3f1430c80ed104103be0779003029e0d42077c11308a6014c07792ee829f172c029811314423c840a69007007e00e414c84610a4e4022089c14f200605348038ab31d620eec0a68ab31d62014c9628f21029e400c02e900700721e1435686b322ce1bb41348439022603ac0768f8f1f8a11941fa4269829a401c01f851b0072485c25c8f8f08be1eca0a7c0ef029a014c01f8bf31c0a4bbc225814f082e3d9c2ce414f80ba377c3da8de7083903be1ad80f101de37746ef90c280a7014c0b68f2080a709a475880532002057c01f81651f8a053c7c787b308be0374031851b007214bc8469009200a140c268825910162eea0a7c03902f214bc29b9009200e27c436b9147029e13441a8d08d200909a602985d1200105de80582611ff1))) (q (ReplayFast.packedGroup 6 0x163c235892c823f248c492817b0c7e19f44df89291262047c495891f222a21141138932823f19f44df89231252421c48f40ef9252248402c89330cfa0dcc1258931042a24944df917701de047c28e8a8904da1e2c3c683450f2a1d343a4855507d609941e2424b92421534118892d128a1e6c39d8521124d08c649580590b1e24ca0e9c92b123e25143cd873b0462074c494423192560164499891f128a1e4c88184c311fe3a4448e910b12320afc48d42278b1a24b210ac2150a9a096a10ac42d09820b841b681d586720562077c92522ee147a020c0591266010497a4059a5ea19741778059125a056429e81d512620fc449a86350142360c6cc85af0546073412b8061082e247c95580ef1245075632e8059125a1ff4054893517de23cc089c19901b502a632181588083247c2a6862d042a24b405488ff0226010449084e5116a242c14585f303aa1efa10ac54d042a153408986490c5a19bc118890b044e381c494894d124508c6089823102b1089e02083c912410856020892080b305644998215123a089c49a85c300b1089e7ca87db0d4a056495c8112842b24cc31b81590a7a0bbc8418f95039a1f543ed87950f561a94113893511aa16dc03f85a30426246c10a890b0f0223fc2fa8930844f24cc7ca87db0d4a1f543d581590a7a18dc84181cd0142170c2d182130f02452c4984041844e24ac12580411245092e49582271236092c48c82af04d224943238925123e0dcc0ac881d0856249a134c3e104b7250c479404188720104054892c84971ff4420422792560f84499801300c223540e681df0b6e014c498898f123d07762968d4f1d75010629d837901fa1e4c48d87fd03ba029417480411265077629d89190c8a0abc34e8427124d02e631e88330db602e448e81dd033e23ca0eec92909e6249a0e9c92f0a490746479891f010f07443ed86a50bda16dc04341d191f6199449285ff08120b4c3918934810f18bc2f98087123a05642dc9199125a24d4328868b11aa13b448c863b014244542d98ea9125100de48f848f093e17fc01b8924837705048dd890a836b42a4324866f0c5a142c48b81b5157603dc0188801090506d62428e9f0af620f2015c02b003207720d8ce471739069e2e188bf05fa3b820cac1950d5642fa0cec0a31a4906362c8818c832b42fc84b83670ac906360ce818d069618bc2d584170a6a06520c6d1930b5618bc0c6419d8b56464c31782f5031b021485041818c5e0b3a0bfd05f05fa0d820bcd0d916fd05de16c80c082bb054413340238b76008a0a9c19d18c5053e0808aca829b2b3456e84fb159d051e17880c2823705640a38af302362d1c5b28427087e18bc6f88d5914da26842d98b351b763aa45b88c9b0cca1f5438f8ccd09aa41a42db84ed0f762d5a0a3ce03171e1c8c3ea8763087e046c5a38b210956327c1b88b3502823562090c31715e5046e08d8121083104966cc81588243048459084b7126104865b2811b024a2e3c31a812116f625a40308e7d02b1048608d800b024a2e3c44791091ab2067c585916b03b204845ab8c33097e156c6084125823604944d182d316ae10ac0a387790fae19920a3cb3502b2125483c4125833e25a208dcd59024a046c5c741259ab218c43378e6b1c0504863e9907319422bca08dc7230faa1eac3ca863502b2046c5bd87cf11ea074208dc1411c05044e05f8930822316ec44e40ef86da139405f8935125203bc8a78933031a040e646892681df1f0c05f89bf01de144434940ef8c6220d2076c92b02b202fc49a85c3124e17dc05f8935082e24a48c984f303761a5c3f68923023224ca073c923124e06ec49440bf8ffa02fc06ec5f7066a0cdc7e140bf817e037449982ef1256162c073892d123223fc17881e9004e0042073c0dd027e24ca06ec9190ffa163c49688ff00f207a400882eb019717dc062ca8b21f502fe2fc80bf123203142c790fb125a23fc03c81e900220d2417540c5817e246449982ef1256162c47f88c705e224b4061c1e9002102fe2fc88d525e902e618b891a8153247c05489230b1a24ac05f80b9124902fe48f8425092602fc49091d302b102fe31684e1116a200c4a940b98ffa238448f80a9925202a42c6892a8153248c324894d0b1e24c2050c90b060e246a02cc0591235021e14888fe8107109c18a407f8c6e15ac2b74015802a292a034cf1f1db5016618b833c80a70a8c2d7832f1c8e195419a818b018a1b9a024c4e109c6186201fc2a71516252201dcf4d1ec6082473f40398c6e096c33040158b7e16ec5244011a3263ac40088053200a025c01f8f5300720054800803b08be0124804840d00b20ef480384770a6e3e3c21080e5030203b43008d6b01c23fe202cc049201200ec01f8f5323263ac4008803900b2044c86286b3140a038429b8b931ff1016601d8015200200fc7a98039200e346c21d8950809300ec00a900123263ac4008803f1ea600e4239847b200e116421d83bd12a100ee00890bd06ca016401d9009031614bc05480490345016600890bd06ca0ecc00a900123263ac401f83bd200e14dc3518421004a028201dc011217a007c8c98eb1007237746ef803b0f0a213c790403b962a014c802840d00b200548008357007e3d4c8c98eb1007600e435686af0e6a1ba41be83d10a9a13ec0f7895c80b3004485e801f002a) (q (ReplayFast.packedGroup 6 0x341a140c11b171902f632b80bc84ef12cc16a41d5886626a207ec4a901fa0de490641b5800631a20bdc7a3098606d2062c2e90da9022646b8f1b01122dc40528b7313d601fc568801305e22dac2c58b6d03d2075203fc0a516e63c6c062817b00fe2daa0bdc0c516da3c6c0bd85b711aa2dd40e7c5c302b105ee4949193014a2dcc0628b6d0c6e2c6425b865f0faa1eac4f5807b02f6073c77884cf176a106a0bdc8d7014605645ae817b1659073e04485f716e105ee29f8dfa818b02245b8858b014a2dcc78d808916e20fc45ba87230faa1e5431a89eb11ae0a8c5b5829702b21f3c58c81cd25561dbc3c09193257a20d492781ce814b24a406288d71e3602245b8817b221607848c980a483c3212c34c8780814b02245b888d71e36031458c89eb00f605ec8858b6d15a207a40ea834b014a2dd4759831d15d5075603a86f5002105ee0448b711632123c0628b6d11ae3c6c4f5807b232605ec5b5853b0dca2cb431682a30b5e19ac042877f0cf505ee044859116e10316044858f16e102960448b7111ae3c6c2d788810b1e2db44f5884115a216445b582a302b21e842db80c4811305644408f1b02f602245b982e9014a2dd42dd81e116d614f40ea8281165907564408f1b11ae05ec0448b7305d202945ba81e103aa2daa044c1e116d605ec46b8f1b0cba0a5c2da8e8316ea235401b80890b6e199413b87da83c317ac15388d682f707845b98ad11dbe1f543b182ed11da169446b817b059e2daa176c17b16d6235c0f08b7315a23b7c3ed86a50b6646645ba81631a9907860f08b3f02f62dac5688b5d13d6109c2c68b6d0a7e16e432289bb15d5078646b817b16d616cc0f08b2d0146285a0f0cb5d079605ec5b58ad10b1a2db44ba89ea82f72b442f58f1b00262dcc31681e1169e191c0bd841911ae139445a8b7515d60c74193417b969e0bb45968b4f167e235c5ae803702f60bf43b6873f16ea217c6a642fd967e235c3b180831bde266a176cb3f0a7a05ec23c41e19e36004c5b98ad10bd6106431688d716ba0bb427288b5229e2dd4575836d063a19040f042ed96322cfc4978da881071d8c38f808285b30c1457542cf8282353215fc30915d50a9e5758d3f0533050420c407f96da0a6446b88d50b6e14ec31b805313d62dc4348807f04063f0214ccb6d152a1f6c3528aeb1a7e3f040e6865d052e0a640598e930ede2dc214cc54d0f4d0a5e5b9829916ea1c8c3ea8795052d0a6644088d51c8e01840e68fc116da062c2ee4297965a2dcc58c837308621552140c323163109b631788ba84d32a74529426585160a3450d425b896a06a2118c90d11d1089e3358ec6842b01ec90941d5804635320e9d1930b910676272819c83a307a40ddc011004f231c0134147a1ea395a08fc5910831039e0cf8986817f345400540b988621f3a050d0a906963552043c9370b6226841c3855908ba16141ee4037806e24ac0508041810e24ac01bc041006d021e01b80b9126206342c58929125a1644499891f001618dc12d90e709da4bd4723884b010d02e697a81d11266163401b85eb017223fc496891902b216e429f826a8173442c4fc8e46810f23fc0a38918806f02fc4988037126601640e8892a806f00dc05f8931126a021c05c82151255021e0ac80bf126224d4492863f24de487201bc087125624d4491803712420de405f81d51261021e04380b9844e02fc49880b91269021e499891f017e24c404388f2806f24d401b89250c7e039c499831b017e197c3ea8763124601644958b6306da132c2d8862f023e13847aa918f0ffd039e01b89251246247c4b880e712560ddc0dd92310f3506ee48f80e71256248c076ce4b02b1039e01b8923126a247c4b88925017e24c42c6892d0b7e0e7c1d980e70cd6177c83140e7923e24941d9892d073e24d405f89310b7e177c8254037806e039c05f8931126a24bc076892b0b1a24b48c985bf11b60702076c03701ce24bc702891f12460ddc97a82e91232056449a8641017e24c40f0831d1235039e01b8923126a02fc49880a11256247c073892909c2130c47f919302b217a490487751215039e05f8931126a38d42dd8158814323cc0a080a0806f24cc02c892b017e24c401b88ff037623ca05fc0bf01ce09a448f80591266153407640bf817e248c49a892101ce16444958231125a074c492891f1956040e6c9894481cf09b447940bf817e040c49040bf91e602fc2c8891f1256099414080e702b102fe4998059125606342c5892d152a1f4c83980bf126a26fc8288158850309944df826d023218842888cff211e1a4a136c933011e01644954265831a24ac02c893301db163c076892c8207247c49a83e1020624a40c684df125608c402c892d126618f429d89450dd61e4c49292f50df60e7c39e85711232092e0f488fe820724d4081826522ed040e48f83e1049624ac0818591126509a62c8892a817f24a40ac80e7125602fc49a8265126618d433187d320e6162c49685c3225a249a073c0bf126a099402c893301ce130421682e102322acc2f440e781ce247a132c91f04b624cc2c8858f125624b4132892f01da03ba132c91f04b624cc2c7892d0b2203b448f825b1266163c49685911242074c26f86ea84b70164258892b031a24a208fc11f124624940bd867d137e24a448f87d10fba096c884893284b7) (ReplayFast.packedGroup 6 0x1c045a8818d16ae0a2c10786ff0df647cc0ac4045804e043c26f910b008a037c972859681bf1884010850108aa0d741a78a32808b349419b81b4807700ec2f3858f16a6179c2c7804501be03dc07740df8b1e037a0b7c3b501ea30320b4c365113d05761f084188287050c2cb414d91ba4b9c85f4139828231ba07bd10b0c9a0664096843501e2120a077c0f10909037e85f864d221618b400182cd1ca5011688585ad240a464c8458003028e011458a828903a60edc2e283ed014f0ffc6cd4045804e442c30b8d8f251900ee2b3910b006e00ec07780f7033e029402292050186051c0f48138808b00ec07b819f0b22159c0778943125e464c0228027069e05bc0b2816d02ba227a022c027006e159c01d80ef01ee16444a1819f125e464c0a3838f02be442c316834f0332227c45b81df025a08b42d792e506f2301c74e87a502d23ae47718e751d4a07a402280df0c3a029a0a3d1930bd103de2b3803b221603dc2cb92350cde050e15c841881ef03dc0ac405184ae0144387413989662b1a07bc0270286159c2ef80ef22160d3c0cc819f01ee04e20a1c5670b72345a09cd015206e080c1038ff1231e3bc207bc0a50a7e00dc2b384a902720ed407b83d7244e2b945c88b4b15960c740a14139814a12a42b385df029a2e4456581e91f2e2b2c0f485671722177c09b8139028e479c7ad414d8c9a10b48e841478ace177c5c88acb03d23af2077d10b00f207f40ff802f006603640cf83b50a2a42fc242403ba2162b340f4856700762d5c077807916b639c439040ef8076442c56681e90ace165c58a80c3057249b42ae91930766092a061c501009b0134847403ba2162b340f480370ace18b42c88b1516a201ec3808a610b5e07848c98eb90a0245dc4b28088804f442c6e48b79028e009c0e88acc804f051c0778b791b92442c01389db13c20cfc01b4027829a16440a380ef0cda185c5bc910b006e009c044819f0376464c0ef803b01862b1c94486e2807707f4002803a804f2de48858027029a051c33686172152442c061839d13160a7c6f0414d828e42a46e4910b057e2b3456e8ac7029a216c0ac414d9b92442c854814c857f00dc8858dc921522de4077814706aa0afa0e8c1d113cd0d561aa833f16b6279c7388c72867f047419f4355964a27846398341863a2b8215fc14716f2442c15f8ad8867f0e7c25083b31f7243d47be403b83fa212c463801d211e00ea14fc07525ca062414f8340857f07444f942979cd635c2125cc43168a0ef41dd900c83bb077482c83bb1dcd07761db83bd1dd906ee31685351e89051e12581dd16f22d0c336861b0d42442c56a81bb1b922c744f79193028e00da125cb790376442c56a90a9170e029427a8355006d07765bc8dc916a6442c5bc90a9170e2b540ee899f15aa00dc23684fb16c1077621280ef033e029427a8d510ec21dac876803681df2de485480ef03ba092c5c38b43052e0afc0cf80a5075a255a15fc0ef16f2092c0f5429781de2de412581eb16f219b40778b1d04962d0c8548b8703ba185c0cf9205014a0a5c598424b81de2de407f866d0c36489c1d841dd81de06ee5bc8dc916a503be0778b791b92442c0ee81bb057e0cfc2c880ef0cda03fc30d8b791b92442c41b8459235a2acc0988027002201f4125433f9b922de407f866d0c36442c07781dd03760afc350883708310afe0e88a2c837706ec077866d01fe186c5bc8dc922160cfc350883708b2009c00881e907220afc2c891ad15662e6447f42bf93e60afc1b089e0867f0774077910b16f2009c00881e913c906ee5bc910b004e06ec19f81dd01de19b407f861b16f242a46e4910b002207a44bf86a11302144451c904d093a23fa19fc1dd01de19b407f861b16f23724885819f244e2cfc27a8027002207a448389ff093a0cfa0ddc1dd01de19b407f861b21520e8491381bb146d0e860778b792152442c0e8898483bb07741c8d0a901de27dc0ddc1e916f2442c0dd41dd81de19b40ee8391074200dc24b811d01861f247d643a1833e25f408088fe872307740cf8dc9132e040401b41dd81de37241c889e70742164458a8b5106ee2d440e781dc87430e446e48b57014a10e48548c8122ea21121c8c0ef1b92442c052849109ea00dc08e833f940e4132077c0ef074219b407f86330c362de48548dc922162b5456c85bf067e1a844ea90e8867f0e4419f40ef874219b407f863316f237248858591159a2b544ed8ac715a60e7c07783a5159503be2c8866d0c36372488586a1106e116407791ad15662e621d2c49306ee154a1d0d0a922162b7219fc66d0c2e2de48548dc922162b344c58add15aa067c052839d15b216fc19f439d8b2248145638ad30dde2b221c8d10b029e00da1c1ce9d1dde119c774437f94fa05621bec37d096e00da1bec91f09462c521bcc37910223b321bccbd7180d0d961b3882906ca04dc5f143699f4604d4766436798ce245410482071e8d0d96414881084eb09d44884363885a0b021b0c499108d0d56044835108562d821a8c49d0f110d163e78158867b0b2c41888b8866f0e1c150893700b60c8a194c7cf082e10c2193c2910be50c8e1ee845c863f0ba404243179a0a0b9a18ac29122a10c4625984ad167d0c064f2810112f90bf643982ed86e61a0a16ac4e31a490b3e31c849a854f212c4b0429786e2))))) (q (q (q (ReplayFast.packedGroup 6 0x463c0aac1c1029f17a427e84650b91053622f85111dde3a1c74e89bf023a04ea07ed17b118e0942077c45f085613e436840af8d2617a423184fc813f00ec47f80ef029a027c47f803b08be442c0af80fd21ea02bc0a783d913b60dfc7dd414f9c0e479c2f440fd829e05340af8155013e23fc01d80fd023a3d0c6cf8e0713d2055c0b08f1917d62a0420d4157823a3e0c3a88185014a055c350415f813e2ec20aac09f12f9053647f809f0602043c01d845f221605344ed811d18ea3d0a0a7c03b08be442c63a414d91fe00ec24b89e4813f23fc01d809f01df12844f0409f91fe00ec22f910b01de163404f84e718ea464c4f08147139e379c4f9814d023a28042b68a02829b3a741d98fb9077215747db409f81de163404f88ff0076442c0a689db13de279408e845f13c20dc41d9839f20aa3ee486e8130829b027c4f140fda216276a077c027013e23fc01d845f221618b41a1834b069e31d407e80ef045a057c6cf8fb31f46097c0a68f8d231e3a740a7878f1e31053e12687a4829b097c6cf815f11fe1e7c78c87c302da059c3d282451d3a3e0c0c8890881fb117c63a815f11fe077c0778f8d1f663e8c12f879f1e3205c40b68a2708ba07b47db40ef823a276a072cbfb21f5037e0a382b8807700ec02289e6813f051c316829680e3047c1c74045807623fc022807113c6027c05280df0b1e16444f7894313da279429d80fd13d1037e20c809f833e0112038c03b008a067c3168045014a23fc4f09193096617a414b4045a326193447f910b0c5a278402280af021e01c4077858f0b1a1df40a680a5096617a45d880479c0e1062022c0450c9a23fc885809f06023d9443880470832163c84b409f808a464c32688ff221613c404f827f02aa21e48534047885a23740238488813f0db44f08399212e163c2c689ed013e03944f2409f895a11043a383be808b27848c988ff0c5a346c4f28301095a13c47438f7906ee0dc41dc89ed13c63df42c685910b6202340ca403b8076011406f9193013d03fe590828b14b5027e01b864b0b1a163c885814f21a205ec43888eb00f6074c455809f01fe18942ba857311ba05644af85bb03ba3bc207fc14f21a221c4013910b11d600dc31680ff035606ec0b781c30bd106ae0a790d110e223ac2c681df03c217a40d541e1838600da07fc14f21a221c40e988eb01fe163431081e10356077a0f0c03700f634d4256810106ee3abc3fb8ee320fe0e3a0e9c03711d601ec0a790d110e23a1c0e1c4ad1a6906ee02b8583072d06ae2c7862d0119053e885864b1c8616342c7862d021e0d8c3be8421029b15d40a7810e81ff00dc885864b1c8616343168b1b232603fc08783630efa160c2ba814d096602240a7c4810e9604b20a6c027069e227a07fc58d232600dc58d807b029a03fc743414d896612b40448871168104b6002810b24ca434c0668aa5251503fe325858d221618b407f88731eca346c903842d0fce46b433988dd056a15fa07ac74b083103967b288710831037e01d880880af0d3c0b440458076442c31680450c9a039407f812d01ea463c02b814d1a3607ac111813b03d2140406f824a829b158402f81df074e165a02bc0f501fe015c0a685610e2222ca0a6c0f501ee463c09680ff2216346c0f5813b03d214047c584010fc904ee48c814f131503d609680ff0c9a009c885813b0f8606ec0a6828506920a8c14e824101ea07ac04f922d0bc630ec2dc88ab104618f42f787c10f7a1d5c83991f31a7a0bdc561414d827603fc0a680f5a40e288468d404781ea011a0a6c14d025a04ec3e1889f0376442c0f5822303562464256814f135506ae3e1910b03d214041da90b1003606ac05b82451d45053609d87c3025a03fc0a641bb82761f0c09680ff221606ec0a680b500360ed209dc98702761dbc2cb85b3115e009c1a4862d00664a2c046413b82764acc3b78596827704b407f813b173e464c0b4414d82d200da09dd10b02760ed40178228827704b4326910b038605341da80ff0c9a006c847889f008e4bdc734813b006d011e21a80310036011c68d414d8c5203d40a641c381fe19340e192f714f6085c09b8036838710b488d8d1a825b03fc013910b0d32070c0fe884b03fe231c00e802f0066036484781ab025a0a9c6fa92f700ce00da072c03b2216039434c81fd1096231c00e81ab054e261a0e8ca5514ae0c7453841ab816a0ebc05b40e5808a00ec0728027069e06aa0ddc34f004d06ae885864d00e2464c278836701ee0556326910b0c5a427413f40f78abe34cc0ef40e5807603bc7fd80e481df02bc85f40e5808a193488584f10c5a037e16690be80e30d8c0874045808a00da023cd490aae1c6a022cb1516a600ec885807b008a2b340f4919301fe2c54013910b0c5a0d2c06f869903fa212c0ff88c7076600bc01981ab01b20554098928b117a0a5461f866920422bc43f280711dd23a741b489091d5e3a941cd80e5012a08bc023869f0f0501c607f81371cf620447458e8d045e0bfc0388a7881bf3ae409b8c751d1d011658a807b16a600ec88580452326037c00281fd01de07a456640ef962a3ae4259808881bf01ec74384b317a207a473c8c3f03fd01168c98b53004e442c56681e9162a01ec1a580451cf23a0403c8e7116b501160138b1500f6442c5a98acd03d20d2c01d804514c2) (q (ReplayFast.packedGroup 6 0x19cc27f85c509fa1154025806500ba00cc1a9804f02d6063c1ef8f2501d21b5c34a81ad035e1404927850480bb19bc216805d013e42ec6ca8020813f196c5ee405d89fa021432d82b708be159c02e848d21a6008416491270a02033c1ef81ad0a12097498b405d8c3e196c23990bb00420b243448588805323e4016865b085a114424492f906b642fc01480cd2516094413c8ca2805310b431888b112021bdc014403591f2019c016865b085a18c4094809f00ba423c057835f072600d40e48333013102be84680a1810a2aec010409f813e04248478057014202bc17a82a31ea902be1c58256814304a447c806700ae00b42168631010a24042cc409f99fa015600e8054810f186474c405580aa013a033c02d010e22c405085b311f2027c094854310d21d2c0b98066813f00b404388b112ee027c2268d24813f00b42168087030222c405085b3013e151402b865b05ea36247aa83170f01028601680871162156c6198b8b0142348c20d40a1805a021c45888df12ee113c692409f805a021c21681810c62196c14d809f09be139c033409f9a4a021e30f8d970146015c8479285010a00841a582f480af00b421686310982015c0438387070a027c30f86d50b1a44cc85f8c78813f021c2d98057098200b421688b10302156c47c81da810f021c90384c1085a33ac02b8099013e1b54050838101660bea050c65b04f5027e043920700ae13042168ceb005a0264001865b0c620d7c972927510762ffc0e483331d590266014810a810f015c260802d0cb610b431886790ce61394273845311620d7c043871701c61c6a043c54b1482007428b4057898200b4216914f0eb20b8468d86790ce622c400281bf0d5100f636e8418805b015c158802d013200f4260874b0c4e365c2d780e3013e041402d825b0546021a04fc055015a096c61f882f0a9d015e158802d00ae026621685b5016203e402d804e80af03d4016403d885a33ac33c84e701c6346c36486a8805b188c32d8631005a12fc26f82330cf500b602b8099035216cc3118e071b6a00b44a182f4805b1b5404c85af005a16cc2168631013e02842f2859305620acc01a83ab007a151a050c2b30562189c311865b0d161a3c2f182db0179027e0168aa08133015c31189cf0351015e3118e070562015c04c89cf187e20bc0f192e2813316bc3118046810f0ac4311865b085a18c44e78d2f187e394202bc02d0c46381c15986270b662e2c1c685651f16021c1a78c3f00ad021e31385b3005a0acc311838d0aca381c5c58f8b0562031431882730546427403380bd0b3500b631180d1005a021c5c581a2810f00b48ae888b018a1672016c02d0c46381c4388c3309be349475640678256068a017c2a3083100a61318067086a04a41598031003600a4017865b03ce052417192c101320334043409980ce0b8c32d801b0252079c9608099116e2a8c2b192c52285026621a82b30062196c9458087830249d2033c1290062006c014802f0cb6423c0338cad235a0b440f38149010e19c4066928b2176341469788ca810f18c4094865b03ce139404c8435056615fa033c62f0036423c0948031005200bc32d826303ce05244bb812c80af20bc129403f8026258a01dc1b9143d009e24c849d123d000e01380030835009e01384df0d6200ec22f910b19b6000c316803f015e1f3201fc003083a062c013803b08be322c28c4027833e00ec22f910b18ea000c01d910b004e16341c78037007e088c09d82fd094229da01fd10b007600dc087803f158e161c589403f813e00fc01d40278076117c1d9810f013e00ec01381eb006e2c7401fd19300f612847434027806e00ec8c9814f0c5a428407b8027021e464c1a588bd069e00fc04f910b00ae45ec03c82a700ce074201fc0272326043c001809f0076442c7c592c5016e00740fe8057123e0e7c12581e9127224fc49d4001800229ec09b82168007464c885803b08be00fc63a8155004e00dc885803b08be00fc63a834f013e000c0ab862d010e13fc3f480a10dc62b1a050c11d1cae03fc7c34087a512395c6358a5a807f464c01d845f004e442c05091bd006e022424e8003013e18b42f4803f0696021c3f285b103be015c0779101083e037a077cc3f220207fc2be90fa810f19e4274909c807f00fc27484e5021d00fe01d8027006e022424e85e908be442c0508003013e42e4288808703be1734902841f007e227c06fcc7100f1021e06f8087021d028607784e901421f0c8f388d918810286001803b006e022424e80ef01be077c01d8027006e022424e809f08be0d3c05089d5194d03be01d8027006e022424e8003013e442c07780050ebe479c1a78c3f03f2227a077c0ef0076009c01b8089093a027c22f910b069e30fc050918f211e2754822896e81df00ec013803701121274001809f08be442c09880ef04364a641a780a1217a0e1c4ea891303be3bbc1048fee826322e409881331aaa00bc55180d913aa07e467140ef821e00ec01b8089093a117c88580a113aa331c0a6400382be13a427280030076117c1bd803b2216028408780370112127422f89d51f0204ec077835082bf00ec01b80030112127422f862d116a1dd44ea85111cbd000e2da803b08be442c7518c752326053c00190bc82ab16341d9815482af00ec22f910b03be2a8c2c681310766) (ReplayFast.packedGroup 6 0xb4c01487231cc9037e019802911ae1994258803300521112019c66512aa037c28580330361037e391896b0cc903461a08b2480bf017c2ca40cf80be44e2066c05f05ad0266134826515260a444ec400d801a15340f78099164a18d409284170c32041c0504099813215340f785d90fa641cc3ea8795164a056458e8e4920be0db46198b1509f62c5a04ccb130eb6105c588400d801a1534021400d839a19642a681ef018e1f54391866506fa25ac115800d10e21d2c04c40c78f2a0d12062c4cd0052133a05ec7c302e202143d292e500ad02c642580fc815f014c36540ad91523412053c47d15fa32aa050c2ed03e1025e04b884912f219f4023809718ca4b7407240978cfa011c0508979012d02862a68dd6812f19f4023809701b62fd42d7866f0c5a176c87d8279106a094a028c7c300a1025e20d867d008e16bc337862d213619f4287804680f3000c6c2406780f207a43358010808f2d940238b3d00ce025c58b91f501d9019e023806716ca2cf44f48827162e0ddc2aa879d0e0e298c10a803680cf2d9458b80470a9a2da4324866f10fe00dc59e8b0110820ddc4a68003159e02240bd8b3300ce2d341c78c7a813f131400140479e2e1cb45b48003098a19bc0234097852227a204ac66b0005024e1138ecc81232ff410082371fb900ce2718de90e4d00c61ec80330062007c21787b080cb30fc550405f80ca017c048866100be219c0498097012a181431d863510ba21f444a88d51c8e16dc27681590c06137204dc37d0cc90246433809101361f54050888281371f5404d87ab00be197404b80950502063404f88d507e216dc0ac88870a7e16a204fc7d500fe1c7c0498097112a136443e409b8e4a02bc04d809f10c1026e7af85b30e3e058c0498097014d02463ea871f10ce017c04980970136004c048822d015a1c540588f5f02c6029a058c7d50e4a02be049809510ba22546138860815b1eac04b80951a22169c8be8ce10c12221c2db88950e4a024c04a83028123017c00987d502b202444288307114d02463d58095012e3444048883f061e20644d0889481231d3404b809107cd029e43a8c2110f9026e04d886681431eac6288158813f0c1c41f409b8faa05643d5809b11c6338204dc05f012e0254616872280bf017c4338065860a218202fc05f033e2244001848f00ca00dc40c81010eca21f2033c4e10ee9019602f88910006131443a405f80be224443e806500cd021e8c9831e80cf000c247809710ea1304793887a80cb08f4001848f0126025c04a8c210eca1dec397803702022064032886f09d21f940ac866f18a222544418dad0b1a221a032c003091e025c0498e1b06e221aa02fc0a511cd016e18088fe801f016c00780c680b708b446b830715d213cc31a911515c1003e1858013001e23542db81590a7a46343328ba50faa1eac11a40578c62075a00cc019114900f601e804b8656325a01ec28305b900be025802905e2139c02b842d005e05d40598bed156621c4042803c80af016c02b805d8c62023202dc6dd00af012c01a8029085a015c25f845100b60bcc09f8a9103e5016e30b805b0fc20084942895b03320f6c467405ba1a633a420d40578c2e363c01092290676121c0cf8d948097139c01a8029085a117c260864d240e0114160804b0676434c010404b89ce012a017c165005e00c4605402f885a2fb4273920710e2016c01783931c461062017c02900ae016c017842d09ce481c01a80ad219e093c60c809a805f21c4017405b80ae139c903814100ba10b467f80b3028216d493180f280af015c014813f09ce481c1798871006a0cec5488e1f1716016c059886c80b7139c216887100ca21b202bc8710f0e106a025ce071a4a1baa01ac029006a13040018c28806b00d43378029027e381c169804a806b00d475384e705a618c445a8418809710644458220806b19bc74c8e0705a6194c2168631196e153c20c402da4c2095a014c067006a00a40e6806700ae00b432d842d0c62012c45881bd010e1d2c02f805b219e346c07c8bed0cf2027c20c82a3021a34ba04fc48f0a723a645d2899c810f10b4318804b00ce196c40f802880ab433c0f1404b805210b43398067231e021402592b105924abc22d404b805210b4339804b005a019c02a8031231e00cc30f866f0ce2196c2c48145253e2f7c129887108b60d7436780a11af501562168673219e187c31890bb00aa12fc63c8f3e80ab19bc32d928b2176365468f8d7b231e0282025c673005210b41d590d32516012c22d918f010a1f646cd404b885a00a433990cf00ce0e4c869918f014d00a6014806700ae10b4025867308b62134338805d04ae1f0c1ae928d0109012e03380571182012c016842d0c623594014806700ae015412a825100ba381c0438065992a2fb202ec2a30b39015647c804b005a22c42bb842d0c621c5c02a8c8300ba09bc682865b05ce0b7c09582a480bb00a443882570162106a02ac65b02520c5a025c067006b015c2cc4029805216bc2da867100ce00b42168631006a359442b8418806b019c01480570b5e164a014c055009600b401488b100ce10b4318805d006a15fc2a54035806a00b401488b1009618c42a490f3112d017601a865b005210b431890f30911012e0168029006a196c31890f303a900a601a908f005230cc15b842d08be))) (q (ReplayFast.packedGroup 6 0xc04dc66b0109024658e806791d6019c0488445002e026c4d982a3033e02f4139409b801a0ba44d940678ace111403385df101a003400b809b24ce0a642cb409180ce159c05385df101a024404dc04d0d2d024600b800d1dca003400b92670146029c590809b012202c40068003091e019c2b3880d1642026c0618c9110b23262061cb210a7e09ac4f040b1987a30d461b87f118610246048809a8147019c2b380a7101a2c8404d8017001a2f140518bb90162499c5df87f1177902c671c81b4814f026c00b800d0c5a029c5de80b109e613ec5df8b1512ca48cc80e80208163003400b8445014e2ef404d81590b86164458d853b0c7a38ec3f583cb0d8e48145dc40a7813605642e1800d0ace11144f085911636005c05881e90f42069c061817f054630d493384f3186d028e590809b088a05040118b1a81372c94033c9b3001a07bc2b3809b001a27840018ac70ace019a04dc5910c92210419780d31875024618c8c7313c1005e0ac86790ce20034570801716424b941a3401795c219e400b81ef04da0d1a00bcae101220c1c5928a5b0b6a005a048cae10cf219c458d8d25068d005e00b853d0b7639ca00bce0f1621003600b800d11d5005e048854d17c900360488b2305de00cc3ea879502b239241b686350fb61a943d5844511ea02848cc802f001a2c8400b86210db902460ac8b23088a2c6c4d98031011a2c843218b24801b00cc3ed86a523322c84006891e8103010c05b80e480fb01f40408042810700c4733408180622124040895501061684040841a810700c4041896900661f6c3528db71cce358404881cd1d26037a048c033018e1f52041c2990103010c03e80830a1a0204337807d09c6012469284ae8107138c6f4408180fa010c0248335031a375c5dd407d80622e72024c0311091010632486550082010e018813e80832d240208281008601240568b7c809319244fa86550ca22e143298b5915b6029c59140438c921bc2020c6490ca217ac2cd403f81e23e7c192800280732ff40488aad1e5500c6018866f007e00e416a81e504da16cc2948e4700821e8c48b8da30145010601f8031007209b42948e4700921974178866f05aa137c087918f0a6631d403e88f2807300fc018808d084100c601f80311342261a018c0e7130e00fc00580390cde378c3558aa300620cbc72384ed010201042738c3902a221a2018c03f0016156401f800b0062157c0b14031807e002c5518de3007218bc33780430442253c0188e088087255433287db0fba1a9439d809b023501064aa80828073039c4c38653007e00e406789a111ae297c0ac896d00820c1c57384ef15d101065318a6107960b3a01cc6510072332201fc0f70332010c0098aed01fa010c07b803f008203fc1988da31516374c2e740ff8d1e13b4041d1210111010607b804301fa00fc31986530106004c32f87d30ed602245698b5f16a246a402040838086004c07e80f70cde1a6c01f86650faa1f7439d852519ea020c59f403f86fa00bc01f40fd833e03da07ccdcb1ba6092447c40f781de010e021865d07e2167207aca8b0d1903be0098ba0815b02b40a080b7811a2e72051ce2f253e007405b802c811b02b407788a9011a071c151818d0b6618bc0518835021a094a077c08d038e158463040af8f861dba056c18d0835023607a818d0c5e306c2d9866f139e1644057819d011a03bc89f876f258a02b207ac0f5031a02343178c1b054616cc27583fb080222a465e40f5831a0234445811281df0a8c442878081d3132400140e5909217dc46a40cf8b56058c4c3408d81b20cc42ed91c680631aac5518436800f162c08d800701ca00c45ad8b25161e27dc24f8838806305642c5811b07d200ca015d19914e1001e04680e50a8200ac05f81cd00661f6c35287050faa1c7c3e980e909be03bc692819d06fa0564003803116b6224c4fb8b2516d22bdc59c8639041a08442de842b079641e412e81b30526052c38f874d20ce0f940be836f06ea033a018c4df1b560c4c0cf8031004103be1be80e51cca03b6088815881d302248ad80330fba1cec28e808922ea039601987db0d4a039446a83f10b6e17b408d40e5811a19bc2a0802b017e00cc3ed86a50cba0c2c07280ed01d22e72076ca59064e270a074c1d922ba351437e801681cb0c2c337837d173a0b5452c8839138500ae015865d00d600cc3ee873b0a4a0222071c9dd064e2b7a06fc2a915c5026e6858088811b162c08d402b80661f543b1818d00560234189831b01be026c08d40df8056023418d83130c5e13842d8867b031a046c05181591b56399204dc1591b56026a046c08d031a046c01580330fa641cc3ea87630136038c59480df1655038e01987d50ec600ac046809b031a046c3e9907301c62cec5a6831b0f322c52071c0df167a468c58b40df8576056204dcb5b16962ce48d18b24811b063408d802b011a0794732809b09f6298c4f483072132305a04dc18d0236279c53083072132303a046c31b031a046c015862f00661f5438f809b16b627dc5b49067078e46ec010808d14e1026e0c6811b00661f4c839915302b100ae1e7818d023600cc3ed86a5013647042db85ef050a3dfc27681590cde1f5438f800b01be2e74015815281bf0b540cf8ccb205635b47eb409b8cde0cbc5ce82d5109100ce04d803301be) (q (ReplayFast.packedGroup 6 0x399446b8e03096203b202cc04d0016016404580bf1d7e20b2045c04d001601640a0800d137a30943328a5f0fba1cec67888d680b3013400580590baa197400b859a80b30134005800d00b212ac00b865d0b623d541b686650faa1d8c043c703008d0166006804d0016016461281e51329016600b865d0502010c0ac81111695005e02680ad009a197400b807d0891005e0268017019e015e32e8448802f013432e808d002e2e72026c13f00260034026819f01dd013604484b100622dfc64680479e2e015c02683e1083201642c88b5f00b2000c02384c1009a0f842c8838f001a0dcc04381df104e19ac7f34087801a01341b980590006011c26083e10b220e3c8c985c5189e4b92023c047010e016404b859116bd011e023803700b2015c5b48acf014a2d341ea8ae8810f015c0ae804c80af067c02b404d80b2000c02b804d1656021c03682b8810f00dc5af80590006123c00689e907462cf2036d19301350136595805900ae139c8c980030e5a026c3ba404780ae016478b804d0b22011c001848f10fe2d944208b6922961f1c0cf873b0a4a0292026c0470ace015c02c8f17009a0ba40068597240a2d7c59589e906e625143cd87310e6e01b459e90e1169a381401b8277014901b60068b5f008e016402b8f17009a159c2cb920516560ba439e86d501121bbc5a6404780b2011c2c78b60808f2d9402c80470b1a2d82023cb5f00ae016478b804700da17ac637404d809a0c7a036c4e9010e1dd2023c0590bd6011c41387ef02b101ae03f84a5087901660358059160101ae1828ae880b301ac02c85670a9a166202cc06d01162d9c035801300661f543d5879500622da431a805716c22d940838b3d00b21d6c59588f502b101b65b3806b00da004a045c5eb0df201aa036c0330faa1e54413834480d72d7c3968057033e2d9c0188b690e461f6c352806b00da466467b406d96ce00c45b487230fb61a94035919900da2a7c1be90cc80db01ac5b3803116d21c8c3ed86a523321f7439d8057005e230c292406b811a2d92033c0090fd101961bb800c80c7464c743405f8b66384450640579d422ba2004d19300ae14bc9618009011e34ea004c05700ce18bc318805f0012018c70a8e41071e4bac1ad9097150a0f846ae8cad212636746be80b101ca373a031c0570a56022a004c05f00ae019c316863100123854239852b098d002602f805725be019c33b862f0c6219d4036834d082e022c03580091a6e0fcc42985670b0635746f581f51b9e099c0a880648013015c02f92df00da105c045806308fe367422f85f71cc209841f080e10c5e18b472a83570b32103c02b92df0bd6159c2c188cd1bd6167c0048dff032e38da031d2df0bee015c20b808b0c6218bc33a8677069a18340318510811718b43188473098d01b6078805680bf01b4006862f0c620e3c045805e811f18c4045c0570c5a14ac267406da5be105c318862f0cea19dc1a682e500ae4b7c3068613082e01b428889ad091101b696f806b8bee1834031c0f501ba294202bd2df0c5e183431686310c26030c00680a70c22015c241805f06da0e3c1f683ff07c2105c0358e4d1caa357420883590bee1a2c04787df0246003c01987330faa1ae43ca87351c920f4a02fc0d7077a0eec71f405781221844053800d00ae030c96f862f0c62017c28d8417071e018c1de80bd0c1a18543168613090e4afc64e8d75067a03ac07383d70116067c64340638bee0384031860d0c263984130841500da117c243833d1c6e060c33f8507019901b63178631071e390445188c91bd5017e0488611014e003406192df0c5e1834318806d0bee1a2c9618e4100be228c3ef8deb06ee081c409405f81224b7c06186110bee015c053805f0c5e18b440b405f8bd6183431686310c2642f485f84870ace23b407080630c5a398402f8e3705960bc2036c0910c224b7c2f586770c5e18c433a838f07fe425c1ad8bf307c20d3465690930162031c9618d5d11a2096403640c79b9e32746b440918c22003496f80670c5e18c470a8091071e105c96140b18b0602c2053c00d01864b7c317862d0c6203446d080c71cba029c26780d31c9d031e0338e19001a030c96f862f0c620ef41dd8e451c9e0e3c1ff888920360f8420b8d5f1ba202c406340d1801a18bc306862d0c62184c08b86111cba121c1de80d100d5039e318810e80af4b7c02b80c2818f0c4426940578c5e18b4318800d00ae105c29b838f018e38a2072c23b0439034e1dc80d1882e0e3c72240c7877a3882061c60d0c26030c0638d3b090e02f2063c62d0c62132c24780c325be18bc31686310a460e640068469082e0e3c6988d2b18da0bc401991650785030e316863101864bb469d40c380ce349c31686310cea327468980eb236e35fc68782571a3a08ec487800c817b18b43188738816302c405e8d1d040e36fa05ec209197502c60338d271b8a08146ec40a78c5a18c423b84ca8123019c69383bd1c15023e317862d02460bbc3ef40678c5e18b496b40179d4e023a006c00d00ce2c7400b858d17c9005e048800d002e2c5426180031365005e00b8ac70cfa0344570891f055e2e9c58b4017801a024400b898915f22b84799808724cd024604880a717c902462228091014e2c6c006858f15c22c8420c83091322008c0ac40a780ce2c742c6800c8147) (ReplayFast.packedGroup 6 0x2e0484f4007800e0b64016c0170b2201046eb80cb007e0104753866f012e00340218395008e36dc2138013000e00b45838afb020601aa021c5911ccd010601686f3109100fe4c3802d00a62e72019c591002d00b600b802d000e17dc369402d802e192403c866f002600b4019846f1ee900ce00b8649006601e40c98791091900ce00b80330cde046401f4033802e000c96e800704421322016c0c3217d005e030800f801e0132009c0130b1e0132009c0130b1e003a009c58f00c1001e3378067013a004c00b8041013a063402383e102b20f2c0168043000e1a2c27684d50ef61cac02491e2800f027402381590796063400385b70bae492c019807c805b02740c6802d000d005e023809d031a001c00b85b70bae01f40ac83cb249600ce3d6874f128a003200bc09d182a16bc00b8c150b5e266460a85af031a003404e865100fa011c0ac80070a7a25143c9870b00ae37b2016c159001a15343d182d3008e16dc20b803317f2004a007c00f082e003c0cf802d011a16bc024838f0a9e14d404582470b8900d68c780ae801f00b40068037099e23b48c980350062043c0078e86806b16bc01688ed099e464c2f4808b006e00340468097198a0124771800f80f6003a016c02d010600a405480530a2200d404682a30b5e02dc0458051001a00dc062917f00fe01ec77740b7a3261a4a054c02d010600a402382a30b5e3a2460a815b016e0cb48a185190f8640743b44083810602a474440b780424a143a1928a81531b2c1518a8d2289020e151802d0d96020c0238d950836381c0ad91450d0e1f0c3b440838cde381c20d408189e61a12003c00716f901fe003876680fb001c5c24061800e2c3202bc00717e1013600386f08097001c3844049800e31b2021c007198500d600381228067001c5184031800e210a00bc00720a5004e0038b36801f001c4fa400b80162ad41488a8e80170a1c1458c5c800f001c0058420800f004c007808d000e015a009c013027e1974003800b001e005c42481411b5e037c03f81591c6636dc6de8046802f004c00780b71091004e0038969027e00cc3ed86a502b246646d7400b8016004c00381c48027002c003819f1b5d002e0098987001e004c0c6811b143a003c0c680130b660794005801703b245442dd82851c5e463c94f8697141a34d200bc7230faa011c3d586351ab228748a885bb050a38bc47982130d4e42144c94013801e06340cf80a912d1003e009800f1741004e0ac8017002600c4026819f000e1c8c3e99073001e197414080890f96033c0414031800e003c5bf4013800e003c5bf8013002e00c408d8315041500c600b813f00661f6c352800f18ae466462c4017801e399c0cf804d0062001c00b800f005a01fc0238963191a2dfa018c00f15d9001e02180330fb61a940188035000e0c140718968806b012c03e8f2d0101001e03e8049006a00c4021804b000e25a402180330fb61a940188b0925722c1a025c031002f003c7334013802e004c28d800d184a36c400940178026003400b84b10d9a00ca009cc55011227740cf84f6801f153402680330faa1e54007815924b60032007c00f0096004a016c02d0db9003e00780de8097056401987d50f2a02e4007c2ef00661f543d58795001e05641a2853d1c9207341b68c0900c2035c06c87810ede084c61583c70802023c025802081b3035c1778159001e16d408d8e83006200cc0ac800f0faa1e54724836d068a07343d5853d1812071206bc2ef00661f543ca8345039a1eac0ac800f0a7a39241b68c0917390186007854d01f1003e0ac8849002600cc3ea8795006215343e781791092004c01987d50f2a1f3c0e684db00c2035c20b800e81af011c424801300661f543ca87cf09b61f4c839871f0062153452b83090fee035c044912d1c1a270c7d482f9020e135c96640d789b6212400980330faa1e5419440b383122234456404f86e20032016c02d0ce2013c12b87c3005a013c079928f0109013e338802d0166013c00e8f40816702cc3e180d6805b463c04280d906960084343834f004219cc338802d1e622f7c62040d9811a04e206bd2850e31034e249800c81a316b404540cf95da00a4253811116fd020e676837d010604446774083810633b205fc4e1011502f6333866b01b2108405f858f017a4292066c3fd011500ae2bb85810055027629b809c814b1574045409d8006212404e87a306f63e7a04ec5f7013a14bc6bc8c1f1ba616342f1409d813a09d405280032479029604e8531014a14ac20e85fb1f3d027604e85310cde03342da808a819b0274324841d0a563dd204ec09d000642a4066850d05d50336063866f01930b540538596818f000c5ce4009801229d2061c009059903060048176817f002406440bd80120302058c009190902b600488e4814f00243dc40a5801222d204dc00922f1025e0048e6a812300243d2408f80121fca02fc0090799016600490a080570024315401780b2463c01589870cba023c02c801700be0132047c02b00b2005c026865d09ca0a8419b80050d92111c178875f010a079426681810b35022e004867a8057022c02c8017009a1974015805f80be1062015c00d0086023c0ac8037096e19943ed86a5005604448dd89f6811f005c701408b801201342d88059002e1974006808b1c222592045c0430282)))) (q (q (ReplayFast.packedGroup 6 0xc3008069017a032c8c9801100621444826805b008d0046558884b19a1000e001904d01964402001c00316a6032c04484f5170d000e07b80ff0022032c245902900d202f4080803103d2000a080c069017a0404065804b01c240f2080c4f5011103fe073821e81ef13b41d98d0d006a42b407386f4806b032c01a405781ee3b4c02b904081ef01240358ed0804f034c0138b3e815f02bc07f809300f203da07fc04900ae3b2a057cec9205a01ac81740a581d602a2015c2c5005500b602e80a48007000c057400f805a003a04ec09d001d002e001800a81fb000c0d240938126003a07dc003138103e600188648013000c00440f78486003a07ac0031b0d0266001809881e7000c11840ef801e000c0e5403f801e000c01f40ed800630ba075c00312cd03a6001897281cf240c00740e580063bca03bc00300ed038e001832081c3000c09340df800625a206ec0031091036e00190b481b3000c7d840d780062722067c0030f21032e854800e818f000c5cb40c5a40a003a061c0031a0503066e4800e817b193c00740b98c96003a05bc00315fd02c600182aa813f000c0d0409b800606a204ac003160d02360018b0a8107000c4ef408180062c1203dc003161d01d60018ac480e7000c156407180062862036c66b001d01a6336800e80cf000c52c40618006315202dc4fb09e628ea003c003000d013e028806500f5012e001833a807b101c0484035800636ba018c003189500be27d8046804b000c5ce400d80060baa003cfb1055500166db8003801e000c335800f000a00940878007000613240188037005e3dac0068053232639fa006c00d000a0daa017c00f000a00940878007000613240188037001a2acc1c78e7f0b1a014c4f7925113ce010c7b64025801e001c0028025000500360078007000a000c0068025833e1322006c025001a02cc5d04025805e00d42708024806b003c003800501d100be5d880070ba600dc0298fcd001e001c0028003099200c4087804323260ecc742400d801e00340038005000613248c9802f00cd003601b800f000e001400184c909c2009401a800d00ca00f2012c00f000a043c3ba9193004900f60028994801b003c003800500061324018809d091e056472487930f3641cc37087310e6e110c4f28b3b1696014c31f85bb027a00342338680806b003c0038005000613240188b57168e109403291e502b1001e0078003006a11d42618089000e00f4337804713ee13cc3358e2c807b003c003804b13da00f42c689ee807b003c0ac800309860224003804b13da16444f9800513ca00dc24792b90f7e1d8c0238df70e0600f402d404b82b2003c002800713ca0194001848f1be6109c0234007801e000c261804b000e1082026c5b902b1012e025800e800f003c2c88007006e014c001803508ea11dc238866b0b1e01348c98ed9009e17dc5bf8b771db619fc03480171d9d013e00780350256000c3358591098600140308ed1043201c473f92051036013a030c00f0006130c00280a100ca481443b804f987e036a026c00f0b1e000c3358591006e014c01a84770c9a00148c9809b0c0217dc852806925b22ddc5a180651da100d68c98034807b00144f28065009e27b415c89e2806b00d400780030cd6021400780030986106c9028420806b003c01b80030986022401a866b001e001408780030986464c21080070b220af402381df1ee201840264035801e000c261803d006a108201ec095001d00d62d7803500ea02140c480b0805f00140878025800a02342784005801e02540028083001d0016007800500062acc042844d013e023c5f38596800b464c007809f000a011c014803d0a22000c3358085010600bc61f8421083616442fe860109ca1dd401281a303be1fd4039818703fe429405b406189e605e201ec00f000a020c017809f000e165c1508060800b003c002800700d90016007802f013e000c61f8083089e111c00c80050cd6123c0fd8085064a106c210877501b6180489182250ebe02f40238039007a27644e889c50102271a05bc8ff009a3dc40bc84f30f4d00be0078003013e19ac041802f139e17f40a140b38b1a003a057cbb705222f82054cecf207a01ac02b903b24a240e203fcecf1fca0824811407180e2003a030c11f001d017600784e7018d008600784df098a008408a862120fe4b9420e4021801e131404f84df00ba16cc19b8d25070a0f6401085611f6202ca02ec00f098a137c02e86210d4215e400283ff17be1b1202ec00f09be4b9402e400f80c201fc007842081473b5c8218079208d020e2c7806d813e1082026ceab1f1204d47a6402d805a012e0368002805b00b4017d193010900b63398621005219ac22a8bf30c3e163c32580fb004245649078588805300a40258029005e0132014c4c1005a00a417586d4805300a404184c1005a2122041c029009900c60cf8083006214dc001408d814600c2041c09f00ff067c025407da11a1da2006c3c1001901ee1e2800c80f30ee4006406b8776003202bc3bd0019014e03d800c80a312b40064049876e0032022c4a10019010e1cf800c808312940064017802e1bd201fc09d047d00b622f8044802f09f406040158cfa0052003c02d000e0d0c424802d068600fc7538db6800f005c0068591005a0d0c0098047084e001c7338d8706ee) (q (ReplayFast.packedGroup 5 0x2a043d98007012e369c057809901f203cc022802f0706418403c905a800f000c000802900261084036801b15021ecc08a8629007e009c10d90bd214e464c05c80fb000e006417380af004215f404c80f901e601140178383160601e4830401b8006009c000800f00da017406640018026107406e8001232602cc009809701c6011c06a871121750006001800d232601b406d810f11e600e44c3801b0c52000c00080390166077c00980730842066c01582c902d2007a015c0130842066c00080b30072077c039803f017a22f417381f700de2eec5d58076803f00fc0618bab1385006e00180350056004c01c80730166077c00d4001806a00e4013803b0002100c048401b82d235c2000c0030166077c0098073017a02d400080fb013e006c00f82e7031600ac2c18485086d00ee02e929908ae0e24077803d016900e6009841d006a025c2da80bf013500d62f4922509f900c60288004804f004c20e401780da000a00ac00d0005000600182c5058e0b0c1588623013603641128015017e000c08780bd058a0b1c16186290ce216c40ef80ad006e22f404d809d02d2035c02f8000802b043c45e809b017602745d592f706ce035a008c097071d002e2a685968007000c20d8011001613a48c980388023000c210400b8136000e29b80c1000614bc00a802700d2185c00880c1076600d401880170086002c0199193008204bc047400b8016274c038828d13e5005e00a80c1002e03e2018c0312051005e0608015004e01a430d80110766039c019919303be01043d780171ae100d600a802700d2186c00880c10766039c02b8035204e03e4019919303be005c4f34035802203041d99049005e00d2013c60100e500560739193002200ec06080cb0766010400a80330c0201a4001861b082e04bc1c787e700aa012c85280a4802b004406083b3008200ec01a80cb0b2e158403485df0c36009c074841d1aae3d9c0548015018e03840698c1c804f004406083b30082009c042859705aa4b142b0828f04ad00ee008803b00b6039c03580c10dea212c1d990c1009200548138fe904121f0c7694049802a030406580fd0f8601fa00ac03501960054024403b80b6039c035917b006600ec2e0406b84e2231c00980b080b7039c00882a680af1f0c3d78040809303ac81f404180ae028a018c04900d640945598ec68007464c20d80310026000c1d9805707f600e604280d0802f02dc04280cb214a370c00b82a7007202a45398319155500c600880278006032c1d984190082009c0188b530bbe25642dc904b00d63b6a020c057070e165a018c027197e010467340038006004605c80688007) (ReplayFast.packedGroup 4 0x1401b80512326002200ac00101060014032800b01ca15543cd8731006e014c027400b807e020c116807b00160054019808d002e02cc04a863d039e056429f85ef0f7e1f043de86a50f561d5c8398c5f23d61fe46c6868100ea0e64021818309da02dc0db8e310846182a00ac07b003a004c04a81cf0002005c0418005003600dc2fc80148017006400580950026006400ec07b011a056400080050102019419c400b81020a14005808d0037000401b85af0102020c002801700ca014c02891930bd23b8c04592d9071e101463f4019810600cc04680b300320252005c5eb001500662f58019013a108200cc0010bd6005c2b3800500f6073c2ef8037002b464c02980511de1002e2b3800a801f2e3c148807a801b2e3c090808c8013019c041828b00a6024a001c0050003005c02e800108aa000c22b4001802e017400a86210002003407d80d901b602ac0fd801d06460024047828e801b1884006800101920372006c089002e146c076809b0842106c10d928b0189001e03280048007479c0018387070a1d4c00383d91b35001e01680038006479c02e83ed07fa033c55c80470ed2022a001d1e708960174000857902ca011c078807d083601642fe85968003000c0068003000200a40368027043642f40078013214e464c01f84210036))) (q (ReplayFast.packedGroup 3 0x464c0494011809a17ac00b80050522002c044809d0ace001c2cb80110bbe40da008c04d0bd6005c00282910016022404e8567000e01cc2458e6305aa17bc3de830d20e6269c623898c8017002c02680090066037a005c009006600440038005007e002c5c74011801200cc0038005039e0c14579800b852217c42924009800636e40024007800200c401b400381ba000c06f800702b200240118024801300040508007000a05642dd8e4910c608e2003c001000e00fc01b80011696005c2a6805300a207148c9814700223b8a001c01301ea00dc001806500a23aec3cd8737010d0016000800b002a0204019808d00e6) (q (ReplayFast.packedGroup 2 0x159c0038001006e464c0298ef10bc2003476e40018002001400982870016022400380030066299c01b919300a617a40538873021e018a009c00b011202740038003002600cc5bf81cf006e014c00a85f7206d00562fc8014802700440058089013a159c0038b8f039e00dc0298013091600568c98ef08027) (ReplayFast.packedGroup 1 0x610002002405980f48003005c0058089013a000c0098001039e2dfc019800e800300440058089013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38797 : (runProg 6 (evenMask 217) (s38797,get4 s38797 0) p38797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h109 h116 h117 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38797 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u76 76),(R Z7589 u28 28),(R u1 Z5 1)⟩,⟨Z969,(R Z5097 u84 84),Z969,Z969⟩,⟨(R u104 Z1965 104),(R (R Z5527 u93 93) u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6480,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z164,(R (R Z4288 u26 26) u90 90),Z164,Z164⟩,⟨(R u71 Z1175 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2234,(R Z5673 u100 100),Z2234,Z2234⟩,⟨(R (R Z3232 u61 61) u64 64),Z6739,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z453,(R (R (R Z4754 u76 76) u84 84) u93 93),Z453,Z453⟩,⟨Z1464,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1464,Z1464⟩,⟨Z2418,(R Z5831 u109 109),Z2418,Z2418⟩,⟨Z3509,Z6892,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z723 7),(R Z4914 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1743,Z1743⟩,⟨(R u116 Z2648 116),Z6168,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3754,Z7167,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4123 u84 84),Z7669,(R u65 Z24 65)⟩,⟨Z1049,(R (R Z5132 u84 84) u100 100),Z1049,Z1049⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R (R Z5577 u93 93) u117 117),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2959 121),(R Z6538 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,Z4367,Z247,Z247⟩,⟨Z1217,Z5261,Z1217,Z1217⟩,⟨Z2251,(R (R Z5694 u100 100) u117 117),Z2251,Z2251⟩,⟨Z3326,(R Z6769 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z515,(R (R (R Z4788 u26 26) u76 76) u90 90),Z515,Z515⟩,⟨Z1572,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1572,Z1572⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z5978,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3575,(R Z6961 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨Z1787,(R (R Z5427 u93 93) u117 117),Z1787,Z1787⟩,⟨(R (R Z2740 u54 54) u61 61),Z6222,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3786,Z7241,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4192 u26 26) u90 90),(R Z7741 u28 28),(R u1 Z40 1)⟩,⟨Z1105,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5596 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6614,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4526,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1364 u28 28),Z5312,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2271,Z5759,Z2271,Z2271⟩,⟨Z3378,(R Z6819 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4816 u76 76) u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1605 u93 93),(R (R Z5376 u26 26) u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2535 121),Z6020,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7046,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R Z5047 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1842 u52 52),(R Z5448 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2833,Z6352,Z2833,Z2833⟩,⟨Z3828,Z7308,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4259 u26 26) u90 90) u93 93),Z7827,Z88⟩,⟨(R u7 Z1139 7),(R (R Z5199 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z5647 u117 117),Z2194,Z2194⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6698,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4650,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1390,Z1390⟩,⟨(R u126 Z2388 126),(R Z5795 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,Z6856,Z3437,Z3437⟩⟩,⟨⟨Z657,(R Z4861 u76 76),Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z6092,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3707,Z7114,Z3707,Z3707⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z5507,Z1924,Z1924⟩,⟨(R Z2873 u117 117),Z6416,(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z3866,Z7515,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4014 u76 76),(R Z7594 u28 28),(R u1 Z12 1)⟩,⟨Z982,(R (R (R Z5103 u84 84) u93 93) u100 100),Z982,Z982⟩,⟨Z1975,(R Z5542 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z6500,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1194,Z5238,Z1194,Z1194⟩,⟨Z2239,(R Z5679 u100 100),Z2239,Z2239⟩,⟨Z3257,Z6745,Z3257,Z3257⟩⟩,⟨⟨Z484,(R (R Z4765 u76 76) u84 84),Z484,Z484⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2427,(R Z5837 u109 109),Z2427,Z2427⟩,⟨Z3517,Z6897,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4926,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1756,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1756,Z1756⟩,⟨Z2665,Z6188,Z2665,Z2665⟩,⟨Z3758,(R Z7205 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4130 u84 84),(R Z7693 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R (R Z5582 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),(R Z6554 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R Z4402 u93 93),Z269,Z269⟩,⟨(R Z1232 u72 72),Z5283,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2255,(R Z5701 u100 100),Z2255,Z2255⟩,⟨Z3339,Z6795,Z3339,Z3339⟩⟩,⟨⟨Z535,(R (R (R Z4792 u26 26) u76 76) u90 90),Z535,Z535⟩,⟨Z1579,(R (R Z5364 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u80 Z2484 80),Z5988,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3608,Z6978,Z3608,Z3608⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z4953,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1791,Z5433,Z1791,Z1791⟩,⟨(R Z2745 u61 61),Z6244,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3801,(R Z7250 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4206 u100 100),(R Z7751 u28 28),(R u1 Z44 1)⟩,⟨Z1115,(R (R Z5183 u84 84) u117 117),Z1115,Z1115⟩,⟨Z2167,Z5610,Z2167,Z2167⟩,⟨(R u121 Z3045 121),Z6628,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4590 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R (R Z5316 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R Z2290 u76 76) u100 100),Z5771,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3386,Z6831,Z3386,Z3386⟩⟩,⟨⟨Z615,(R (R Z4825 u76 76) u93 93),Z615,Z615⟩,⟨Z1637,(R (R Z5380 u26 26) u90 90),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6036,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3654,Z7083,Z3654,Z3654⟩⟩,⟨⟨(R u65 Z856 65),(R Z5060 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5453 u100 100),Z1876,Z1876⟩,⟨Z2839,(R Z6364 u28 28),Z2839,Z2839⟩,⟨Z3833,Z7489,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,Z5652,Z2209,Z2209⟩,⟨(R u116 Z3106 116),Z6717,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4670,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),Z1427,Z1427⟩,⟨(R u126 Z2394 126),Z5800,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,Z6865,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z682 80),(R Z4866 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6114,Z2632,Z2632⟩,⟨Z3713,Z7124,Z3713,Z3713⟩⟩,⟨⟨Z926,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z926,Z926⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5512 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2877 u103 103) u117 117),Z6428,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3881,(R Z7524 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u76 76),Z7614,(R u1 Z16 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5113 u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5558 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1200,(R Z5243 u117 117),Z1200,Z1200⟩,⟨Z2243,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2243,Z2243⟩,⟨(R Z3261 u128 128),Z6752,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4774 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R (R Z2448 u103 103) u109 109),Z5956,(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,⟨Z3524,Z6905,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),(R (R Z5417 u26 26) u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2703 116),Z6200,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3763,Z7220,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4154 u84 84),Z7714,(R u65 Z32 65)⟩,⟨(R u30 Z1078 30),(R Z5150 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),(R Z5587 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6572,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,Z4430,Z292,Z292⟩,⟨(R u121 Z1276 121),(R (R Z5288 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z5714,Z2259,Z2259⟩,⟨Z3353,(R Z6808 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4796 u26 26) u76 76) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1588,(R (R Z5368 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u104 Z2491 104),Z5998,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3613,Z7016,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4967 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),Z5438,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2815 126),Z6260,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3808,(R Z7256 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4231,Z7772,(R u65 Z64 65)⟩,⟨(R Z1124 u94 94),(R (R Z5189 u84 84) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,(R (R Z5628 u109 109) u117 117),Z2177,Z2177⟩,⟨(R u121 Z3055 121),Z6644,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4610,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1377,(R (R Z5320 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2310,Z5780,Z2310,Z2310⟩,⟨Z3413,(R Z6840 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z623,(R (R Z4839 u76 76) u100 100),Z623,Z623⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5384 u26 26) u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6056,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7096,Z3663,Z3663⟩⟩,⟨⟨Z877,(R Z5066 u84 84),Z877,Z877⟩,⟨Z1893,Z5474,Z1893,Z1893⟩,⟨Z2849,Z6390,Z2849,Z2849⟩,⟨Z3854,Z7497,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4272 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5207 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,(R (R Z5664 u100 100) u109 109),Z2219,Z2219⟩,⟨(R u126 Z3197 126),Z6723,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4707,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2403,Z5810,Z2403,Z2403⟩,⟨Z3491,Z6880,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z693 80),(R Z4874 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1723,(R (R Z5400 u26 26) u90 90),Z1723,Z1723⟩,⟨(R Z2637 u52 52),Z6128,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3725,(R Z7134 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z943,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z943,Z943⟩,⟨(R u104 Z1953 104),(R Z5519 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z6448,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,⟨Z3885,Z7563,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4059 u26 26) u90 90),Z7637,(R u65 Z20 65)⟩,⟨Z1041,(R Z5122 u84 84),Z1041,Z1041⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5565 u93 93) u109 109),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2955 121),Z6522,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,(R (R Z5254 u100 100) u117 117),Z1206,Z1206⟩,⟨Z2247,(R (R Z5689 u100 100) u117 117),Z2247,Z2247⟩,⟨Z3321,Z6756,Z3321,Z3321⟩⟩,⟨⟨Z499,(R (R (R Z4784 u26 26) u76 76) u90 90),Z499,Z499⟩,⟨Z1560,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1560,Z1560⟩,⟨(R (R Z2453 u103 103) u109 109),Z5964,(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3546,Z6913,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1765,(R Z5422 u93 93),Z1765,Z1765⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6208,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3780,Z7227,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4174 u84 84) u117 117),(R Z7733 u28 28),(R u1 Z36 1)⟩,⟨(R u30 Z1087 30),(R (R Z5157 u84 84) u109 109),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2136,(R Z5592 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6588,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4484 u100 100) u109 109),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1352,(R Z5308 u117 117),Z1352,Z1352⟩,⟨Z2264,(R Z5753 u109 109),Z2264,Z2264⟩,⟨Z3372,Z6814,Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z4802 u76 76),Z555,Z555⟩,⟨(R Z1600 u93 93),(R (R Z5372 u26 26) u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2507,Z6008,Z2507,Z2507⟩,⟨Z3633,Z7042,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),Z5012,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5443 u100 100),Z1822,Z1822⟩,⟨Z2826,Z6280,Z2826,Z2826⟩,⟨Z3824,Z7274,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4250,Z7802,(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5195 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2186,Z5640,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4636 u109 109) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1385,(R (R Z5324 u26 26) u90 90),Z1385,Z1385⟩,⟨(R (R Z2319 u46 46) u61 61),Z5787,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R Z6845 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4846 u76 76) u100 100),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R (R Z5388 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2590 116),Z6076,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3671,Z7103,Z3671,Z3671⟩⟩,⟨⟨Z897,(R Z5072 u84 84),Z897,Z897⟩,⟨(R (R Z1919 u103 103) u109 109),Z5492,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2858,Z6406,Z2858,Z2858⟩,⟨Z3861,Z7508,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4278 u26 26) u90 90),Z160,Z160⟩,⟨(R u71 Z1169 71),(R Z5226 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2225,(R Z5669 u100 100),Z2225,Z2225⟩,⟨(R u126 Z3207 126),Z6735,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4741 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2411,(R Z5821 u109 109),Z2411,Z2411⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4885 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1729,Z1729⟩,⟨(R u116 Z2644 116),Z6144,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3737,Z7148,Z3737,Z3737⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5088 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1960,(R (R Z5523 u93 93) u100 100),Z1960,Z1960⟩,⟨(R u116 Z2911 116),Z6464,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z3982 u76 76),(R Z7578 u28 28),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u76 76) u100 100),(R Z7590 u28 28),(R u1 Z6 1)⟩,⟨Z971,(R (R Z5098 u84 84) u117 117),Z971,Z971⟩,⟨(R u104 Z1966 104),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z166,(R (R Z4291 u26 26) u90 90),Z166,Z166⟩,⟨Z1177,(R Z5232 u93 93),Z1177,Z1177⟩,⟨Z2236,(R Z5674 u100 100),Z2236,Z2236⟩,⟨(R (R Z3233 u61 61) u64 64),Z6740,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4755 u76 76) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1473 u61 61),(R (R Z5345 u26 26) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2423,(R (R Z5832 u109 109) u117 117),Z2423,Z2423⟩,⟨Z3510,Z6893,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z725 7),(R Z4919 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R (R Z5409 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u116 Z2649 116),Z6172,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3755,Z7184,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4124 u84 84),(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,(R Z5578 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2960 121),(R Z6542 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z259,(R (R Z4390 u93 93) u109 109),Z259,Z259⟩,⟨Z1223,Z5270,Z1223,Z1223⟩,⟨Z2252,(R Z5696 u100 100),Z2252,Z2252⟩,⟨Z3333,Z6772,Z3333,Z3333⟩⟩,⟨⟨Z517,(R (R (R Z4789 u26 26) u76 76) u90 90),Z517,Z517⟩,⟨Z1574,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z5980,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3579,Z6964,Z3579,Z3579⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R Z4949 u26 26) u90 90),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1788,(R Z5429 u93 93),Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),Z6224,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3787,Z7244,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4197 u93 93),(R Z7744 u28 28),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5169 u84 84) u109 109),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5597 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6616,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4562,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1368,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1368,Z1368⟩,⟨Z2274,(R Z5766 u109 109),Z2274,Z2274⟩,⟨Z3382,Z6825,Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z4818 u76 76) u93 93) u109 109),Z599,Z599⟩,⟨Z1606,(R (R Z5377 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6028,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7049,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5449 u100 100),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2836,Z6356,Z2836,Z2836⟩,⟨Z3829,Z7309,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4260 u26 26) u90 90) u93 93),Z7829,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R Z5648 u117 117),Z2196,Z2196⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6700,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4654,Z387,Z387⟩,⟨Z1391,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z5796,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,Z6859,Z3441,Z3441⟩⟩,⟨⟨(R u30 Z658 30),(R Z4862 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6100,Z2605,Z2605⟩,⟨Z3708,(R Z7118 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5077 u26 26) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z5508,Z1931,Z1931⟩,⟨(R (R Z2874 u103 103) u117 117),Z6420,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z3868,Z7518,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4020 u76 76) u109 109),(R Z7596 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z5544 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6502,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1195,(R Z5239 u109 109),Z1195,Z1195⟩,⟨Z2240,(R (R Z5680 u100 100) u109 109),Z2240,Z2240⟩,⟨(R Z3258 u128 128),Z6748,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5349 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2433,Z5842,Z2433,Z2433⟩,⟨Z3519,Z6898,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4937 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1757,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1757,Z1757⟩,⟨(R u116 Z2693 116),Z6192,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3759,Z7208,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4142 u84 84) u100 100),Z7698,(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5145 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z5583 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2964 121),(R Z6556 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,(R Z4418 u93 93),Z270,Z270⟩,⟨(R (R Z1233 u72 72) u84 84),Z5284,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2256,(R (R Z5702 u100 100) u117 117),Z2256,Z2256⟩,⟨Z3341,(R Z6796 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z538,(R (R (R Z4793 u26 26) u76 76) u90 90),Z538,Z538⟩,⟨Z1584,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1584,Z1584⟩,⟨(R u104 Z2485 104),(R Z5990 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3609,(R Z6982 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z811,Z4956,Z811,Z811⟩,⟨Z1805,Z5434,Z1805,Z1805⟩,⟨(R u126 Z2809 126),Z6248,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3803,(R Z7251 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4214,(R Z7753 u28 28),(R u1 Z45 1)⟩,⟨Z1118,(R Z5184 u84 84),Z1118,Z1118⟩,⟨Z2171,Z5615,Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z6632,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4594,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,(R (R Z5317 u26 26) u90 90),Z1373,Z1373⟩,⟨(R (R Z2292 u76 76) u100 100),Z5772,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3388,Z6832,Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4829 u76 76),Z618,Z618⟩,⟨(R u80 Z1638 80),(R (R Z5381 u26 26) u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2556 u117 117),Z6040,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,Z7084,Z3656,Z3656⟩⟩,⟨⟨Z859,(R (R Z5061 u84 84) u100 100),Z859,Z859⟩,⟨Z1879,Z5463,Z1879,Z1879⟩,⟨Z2840,Z6368,Z2840,Z2840⟩,⟨Z3835,(R Z7491 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R (R Z5655 u100 100) u109 109),Z2210,Z2210⟩,⟨(R u116 Z3117 116),Z6719,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4679 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5333 u26 26) u90 90) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2396 u109 109),Z5801,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3447,Z6866,Z3447,Z3447⟩⟩,⟨⟨Z683,(R Z4867 u76 76),Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R Z5397 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,Z6116,Z2633,Z2633⟩,⟨Z3716,(R Z7129 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z938,(R (R (R Z5081 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5513 u93 93) u109 109),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2878,Z6434,Z2878,Z2878⟩,⟨Z3882,(R Z7527 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4038 u76 76),Z7627,(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5114 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6512,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4309 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1201,Z5246,Z1201,Z1201⟩,⟨Z2244,(R (R Z5685 u100 100) u109 109),Z2244,Z2244⟩,⟨Z3318,Z6753,Z3318,Z3318⟩⟩,⟨⟨(R Z491 u90 90),(R Z4781 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1553,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1553,Z1553⟩,⟨(R (R Z2449 u103 103) u109 109),Z5958,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3525,Z6906,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4941 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),(R Z5418 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6202,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3775,Z7223,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4158 u84 84) u109 109),Z7715,(R u65 Z33 65)⟩,⟨Z1079,(R Z5151 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5588 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z6576,Z3018,Z3018⟩⟩,⟨⟨Z293,Z4434,Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z5290 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,Z5715,Z2260,Z2260⟩,⟨Z3355,Z6809,Z3355,Z3355⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1589,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1589,Z1589⟩,⟨(R u80 Z2493 80),Z6000,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3616,Z7018,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R Z4969 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5439 u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2816 126),Z6264,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3809,Z7261,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4239 u117 117),Z7778,(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),(R Z5191 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,(R Z5631 u109 109),Z2180,Z2180⟩,⟨(R u121 Z3056 121),Z6652,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4614,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R (R Z5321 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2313,Z5782,Z2313,Z2313⟩,⟨Z3415,(R Z6841 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R Z4840 u76 76) u100 100),Z625,Z625⟩,⟨Z1659,(R (R Z5385 u26 26) u90 90),Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),Z6060,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3665,(R Z7097 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z885 u26 26),(R Z5068 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1894,Z5480,Z1894,Z1894⟩,⟨Z2850,Z6392,Z2850,Z2850⟩,⟨Z3858,(R Z7502 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4274 u26 26) u90 90),Z141,Z141⟩,⟨(R u71 Z1163 71),Z5213,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,(R Z5665 u100 100),Z2220,Z2220⟩,⟨(R u126 Z3198 126),Z6724,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5337 u26 26) u90 90) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,Z5816,Z2404,Z2404⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩,⟨⟨Z696,(R Z4875 u76 76),Z696,Z696⟩,⟨Z1724,(R (R Z5401 u26 26) u90 90),Z1724,Z1724⟩,⟨(R u116 Z2640 116),Z6136,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3729,Z7141,Z3729,Z3729⟩⟩,⟨⟨Z956,(R (R (R Z5085 u26 26) u84 84) u90 90),Z956,Z956⟩,⟨(R u104 Z1954 104),(R Z5520 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6452,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z3886,(R Z7568 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4060 u26 26) u90 90),Z7639,(R u65 Z21 65)⟩,⟨Z1044,(R Z5126 u84 84),Z1044,Z1044⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R Z5567 u93 93),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,(R Z5255 u100 100),Z1207,Z1207⟩,⟨Z2248,(R Z5690 u100 100),Z2248,Z2248⟩,⟨Z3322,Z6757,Z3322,Z3322⟩⟩,⟨⟨Z500,(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),Z500,Z500⟩,⟨Z1563,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1563,Z1563⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3547,Z6918,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4945 u26 26) u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1768,(R (R Z5423 u93 93) u109 109),Z1768,Z1768⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6212,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3782,(R Z7228 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4176 u84 84) u117 117),(R Z7734 u28 28),(R u1 Z37 1)⟩,⟨Z1088,(R Z5158 u84 84),Z1088,Z1088⟩,⟨Z2151,(R Z5593 u100 100),Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z6592,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4486 u100 100),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,(R Z5309 u117 117),Z1358,Z1358⟩,⟨Z2266,Z5754,Z2266,Z2266⟩,⟨Z3373,Z6815,Z3373,Z3373⟩⟩,⟨⟨Z561,(R Z4803 u76 76),Z561,Z561⟩,⟨(R Z1601 u93 93),(R (R Z5373 u26 26) u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2509 57),Z6014,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7043 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R Z5013 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z5444 u100 100),Z1827,Z1827⟩,⟨Z2827,Z6284,Z2827,Z2827⟩,⟨Z3825,Z7279,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4252,Z7812,(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R Z5643 u117 117),Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z6672,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4645 u109 109),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1386,(R (R Z5325 u26 26) u90 90),Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5790 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R Z6847 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4847 u76 76) u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5389 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6080,Z2596,Z2596⟩,⟨Z3672,Z7106,Z3672,Z3672⟩⟩,⟨⟨Z909,(R (R (R Z5073 u26 26) u84 84) u90 90),Z909,Z909⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5493,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2860,Z6408,Z2860,Z2860⟩,⟨Z3862,Z7511,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4279 u26 26) u90 90),Z161,Z161⟩,⟨(R u71 Z1171 71),(R (R Z5227 u93 93) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,(R Z5670 u100 100),Z2226,Z2226⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6736,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4742 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1455 30),(R (R Z5341 u26 26) u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2413,(R Z5827 u109 109),Z2413,Z2413⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z4888 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R (R Z5405 u26 26) u90 90),Z1734,Z1734⟩,⟨(R u116 Z2645 116),Z6148,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3738,Z7151,Z3738,Z3738⟩⟩,⟨⟨(R Z966 u84 84),(R Z5089 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1961 104),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2914 104),Z6468,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),Z7581,(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4004 u76 76) u100 100),(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨Z973,(R Z5101 u84 84),Z973,Z973⟩,⟨Z1968,(R (R Z5530 u93 93) u100 100),Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4292 u26 26) u90 90),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1182,(R Z5234 u93 93),Z1182,Z1182⟩,⟨Z2237,(R (R Z5676 u100 100) u117 117),Z2237,Z2237⟩,⟨(R (R Z3234 u61 61) u64 64),Z6741,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z462,(R (R (R Z4756 u76 76) u84 84) u100 100),Z462,Z462⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5346 u26 26) u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2425,(R (R Z5834 u109 109) u117 117),Z2425,Z2425⟩,⟨Z3512,Z6894,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4920 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1746,(R (R Z5410 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2651,Z6180,Z2651,Z2651⟩,⟨Z3756,Z7203,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R (R Z5137 u84 84) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R Z5580 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z6544 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R (R Z4392 u93 93) u109 109),Z267,Z267⟩,⟨(R (R Z1229 u72 72) u84 84),Z5275,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2253,(R (R Z5698 u100 100) u117 117),Z2253,Z2253⟩,⟨Z3335,Z6775,Z3335,Z3335⟩⟩,⟨⟨Z518,(R (R (R Z4790 u26 26) u76 76) u90 90),Z518,Z518⟩,⟨Z1577,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1577,Z1577⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z5984,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3591,(R Z6972 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R (R Z4950 u26 26) u90 90),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1789,(R Z5430 u93 93),Z1789,Z1789⟩,⟨(R (R Z2743 u54 54) u61 61),Z6232,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3789,Z7245,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u93 93),(R Z7747 u28 28),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z5171 u84 84) u109 109),Z1112,Z1112⟩,⟨Z2164,Z5598,Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z6618,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4578,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1369,(R (R Z5314 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2280,Z5768,Z2280,Z2280⟩,⟨Z3384,Z6828,Z3384,Z3384⟩⟩,⟨⟨Z606,(R (R Z4821 u76 76) u93 93),Z606,Z606⟩,⟨(R u30 Z1608 30),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2542 121),Z6030,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7060,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R Z5058 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5450 u100 100) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2837,Z6358,Z2837,Z2837⟩,⟨Z3830,(R Z7322 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4261 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R Z5649 u117 117),Z2198,Z2198⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6708,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1392,Z1392⟩,⟨(R u126 Z2391 126),(R Z5798 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,Z6860,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4864 u76 76) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1700 65),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6104,Z2611,Z2611⟩,⟨Z3710,Z7120,Z3710,Z3710⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5509 u93 93) u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2875 u103 103) u117 117),Z6422,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩,⟨Z3875,(R Z7522 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4022 u76 76),Z7605,(R u1 Z14 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5110 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6504,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4303 u26 26) u90 90),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1197,Z5240,Z1197,Z1197⟩,⟨Z2241,(R (R Z5681 u100 100) u109 109),Z2241,Z2241⟩,⟨(R Z3259 u128 128),Z6750,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4771 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5350 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2437,Z5852,Z2437,Z2437⟩,⟨Z3521,Z6900,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R (R Z5415 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u116 Z2694 116),(R Z6194 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3760,Z7211,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4146 u84 84),Z7705,(R u65 Z30 65)⟩,⟨Z1076,(R Z5148 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z5585 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,(R Z4420 u93 93),Z290,Z290⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5285 u109 109),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2257,(R (R Z5704 u100 100) u117 117),Z2257,Z2257⟩,⟨Z3351,Z6797,Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1585,(R (R Z5366 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u80 Z2487 80),(R Z5992 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3610,Z6985,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5435 u109 109),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u126 Z2812 126),Z6252,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3805,(R Z7253 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4218,(R Z7763 u28 28),(R u65 Z62 65)⟩,⟨Z1121,(R Z5186 u84 84),Z1121,Z1121⟩,⟨Z2173,Z5622,Z2173,Z2173⟩,⟨(R u121 Z3047 121),Z6638,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4602,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1375,(R (R Z5318 u26 26) u90 90),Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u100 100),Z5777,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3390,Z6835,Z3390,Z3390⟩⟩,⟨⟨Z620,(R (R Z4834 u76 76) u117 117),Z620,Z620⟩,⟨(R u80 Z1640 80),(R (R (R Z5382 u26 26) u90 90) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2560,Z6048,Z2560,Z2560⟩,⟨Z3658,(R Z7085 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z864,(R Z5064 u84 84),Z864,Z864⟩,⟨Z1885,Z5466,Z1885,Z1885⟩,⟨Z2842,Z6380,Z2842,Z2842⟩,⟨Z3837,Z7492,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4269 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5205 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R Z5661 u100 100),Z2212,Z2212⟩,⟨(R Z3120 u128 128),Z6720,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5334 u26 26) u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z5805,Z2401,Z2401⟩,⟨Z3449,Z6868,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z689 80),(R Z4869 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,(R (R Z5398 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z6120,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3718,(R Z7130 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z940,(R (R (R Z5082 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨(R u104 Z1951 104),(R Z5516 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6436,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z3883,Z7532,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u76 76),Z7629,(R u1 Z18 1)⟩,⟨Z1032,(R Z5118 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6518,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4311 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5248 u100 100),Z1203,Z1203⟩,⟨Z2245,(R (R Z5686 u100 100) u109 109),Z2245,Z2245⟩,⟨Z3319,(R Z6754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4782 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1554,(R (R (R Z5354 u26 26) u90 90) u100 100),Z1554,Z1554⟩,⟨(R (R Z2451 u103 103) u109 109),Z5960,(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,⟨Z3534,(R Z6907 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4942 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u100 100),(R (R Z5419 u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6204,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3776,Z7224,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4162 u84 84),Z7727,(R u65 Z34 65)⟩,⟨(R u30 Z1081 30),(R Z5154 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2125 121),(R (R Z5590 u100 100) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3019 57),Z6580,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4476 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5304,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2261,(R Z5729 u109 109),Z2261,Z2261⟩,⟨Z3357,Z6810,Z3357,Z3357⟩⟩,⟨⟨Z548,(R (R (R Z4798 u26 26) u76 76) u90 90),Z548,Z548⟩,⟨Z1597,(R (R Z5370 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u104 (R u80 Z2495 80) 104),Z6002,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3620,Z7019,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z827 1),Z4981,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u103 103),Z5441,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2818 126),Z6268,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3818,Z7265,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u117 117),Z7799,(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),(R (R Z5193 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,Z5636,Z2183,Z2183⟩,⟨(R u121 Z3057 121),Z6658,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4630 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1381,(R (R Z5322 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5783 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,(R Z6842 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4842 u76 76) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6064 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3668,Z7099,Z3668,Z3668⟩⟩,⟨⟨Z887,(R (R Z5069 u84 84) u117 117),Z887,Z887⟩,⟨Z1895,(R Z5481 u109 109),Z1895,Z1895⟩,⟨Z2851,Z6400,Z2851,Z2851⟩,⟨Z3859,Z7503,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4275 u26 26) u90 90),Z158,Z158⟩,⟨(R u71 Z1165 71),(R Z5214 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,(R Z5666 u100 100),Z2222,Z2222⟩,⟨(R u126 Z3204 126),Z6727,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4737 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5338 u26 26) u90 90) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2407,(R Z5817 u109 109),Z2407,Z2407⟩,⟨Z3500,Z6885,Z3500,Z3500⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4882 u76 76) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1725,(R (R Z5402 u26 26) u90 90),Z1725,Z1725⟩,⟨(R u116 Z2642 116),Z6138,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3733,Z7145,Z3733,Z3733⟩⟩,⟨⟨Z958,(R (R (R Z5086 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨Z1957,(R (R Z5521 u93 93) u100 100),Z1957,Z1957⟩,⟨(R u104 Z2907 104),(R Z6456 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨Z3939,Z7574,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4121 u84 84),(R Z7644 u28 28),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5127 u84 84) u100 100),Z1046,Z1046⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R (R Z5568 u93 93) u117 117),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4334,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z5256 u100 100),Z1210,Z1210⟩,⟨Z2249,(R Z5691 u100 100),Z2249,Z2249⟩,⟨Z3323,Z6760,Z3323,Z3323⟩⟩,⟨⟨Z503,(R (R (R Z4786 u26 26) u76 76) u90 90),Z503,Z503⟩,⟨Z1566,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5974,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3550,(R Z6949 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4946 u26 26) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1771,(R Z5424 u93 93),Z1771,Z1771⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6218,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3783,Z7234,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4182 u84 84),(R Z7737 u28 28),(R u1 Z38 1)⟩,⟨(R Z1099 u54 54),(R Z5162 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5594 u100 100) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6600,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z298,(R Z4488 u100 100),Z298,Z298⟩,⟨Z1359,Z5310,Z1359,Z1359⟩,⟨Z2267,(R Z5757 u117 117),Z2267,Z2267⟩,⟨Z3375,Z6817,Z3375,Z3375⟩⟩,⟨⟨(R Z570 u28 28),(R Z4812 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1602 u93 93),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2512 57),Z6016,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7044,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R Z5021 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R (R Z5446 u100 100) u109 109),Z1833,Z1833⟩,⟨Z2828,Z6292,Z2828,Z2828⟩,⟨Z3826,Z7287,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4255 u26 26) u90 90),Z7814,(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5197 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z5644,Z2188,Z2188⟩,⟨Z3071,Z6690,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4646 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R (R Z5326 u26 26) u90 90),Z1388,Z1388⟩,⟨(R Z2321 u61 61),(R (R Z5792 u109 109) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,Z6852,Z3428,Z3428⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4848 u76 76) u100 100),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z6086,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3675,Z7107,Z3675,Z3675⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5502,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2869,(R Z6410 u28 28),Z2869,Z2869⟩,⟨Z3863,(R Z7512 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4283 u26 26) u90 90) u109 109),Z162,Z162⟩,⟨(R u71 Z1172 71),(R Z5228 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,(R Z5671 u100 100),Z2230,Z2230⟩,⟨Z3211,Z6737,Z3211,Z3211⟩⟩,⟨⟨Z436,(R (R Z4751 u76 76) u84 84),Z436,Z436⟩,⟨Z1458,(R (R Z5342 u26 26) u90 90),Z1458,Z1458⟩,⟨Z2415,(R (R Z5828 u109 109) u117 117),Z2415,Z2415⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R (R Z5406 u26 26) u90 90),Z1735,Z1735⟩,⟨(R u116 Z2646 116),Z6154,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3739,Z7154,Z3739,Z3739⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5090 u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1962 104),(R (R Z5525 u93 93) u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6472,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),Z7584,(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4010 u76 76),(R Z7593 u28 28),(R u1 Z10 1)⟩,⟨Z976,(R (R Z5102 u84 84) u93 93),Z976,Z976⟩,⟨Z1969,(R (R Z5531 u93 93) u100 100),Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z6496 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4295 u26 26) u90 90),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1193,(R Z5235 u100 100),Z1193,Z1193⟩,⟨Z2238,(R Z5678 u100 100),Z2238,Z2238⟩,⟨(R (R Z3235 u61 61) u64 64),Z6744,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4758 u76 76) u84 84),Z473,Z473⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5347 u26 26) u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2426,(R Z5836 u109 109),Z2426,Z2426⟩,⟨Z3515,Z6895,Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4921 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1755,(R (R Z5411 u26 26) u90 90),Z1755,Z1755⟩,⟨Z2658,Z6184,Z2658,Z2658⟩,⟨Z3757,Z7204,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7690 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5138 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z5581 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z6548 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R Z4399 u93 93),Z268,Z268⟩,⟨(R (R Z1231 u72 72) u84 84),Z5282,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2254,(R Z5699 u100 100),Z2254,Z2254⟩,⟨Z3337,Z6794,Z3337,Z3337⟩⟩,⟨⟨Z519,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z519,Z519⟩,⟨Z1578,(R (R Z5363 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u104 Z2482 104),Z5986,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3603,Z6976,Z3603,Z3603⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R (R Z4951 u26 26) u90 90),(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1790,(R Z5431 u100 100),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z6240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3792,(R Z7249 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4204,(R Z7750 u28 28),(R u1 Z43 1)⟩,⟨Z1114,(R Z5175 u84 84),Z1114,Z1114⟩,⟨Z2166,Z5608,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z6620,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4582,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1370,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1370,Z1370⟩,⟨(R Z2289 u100 100),(R Z5770 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3385,(R Z6829 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R (R Z4822 u76 76) u93 93) u117 117),Z609,Z609⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5379 u26 26) u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6032,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,Z7082,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5059 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5452 u100 100),Z1871,Z1871⟩,⟨Z2838,Z6360,Z2838,Z2838⟩,⟨Z3831,Z7346,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4263 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5202 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z5651,Z2207,Z2207⟩,⟨(R u116 Z3105 116),Z6713,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4667,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R (R Z5331 u26 26) u90 90) u93 93),Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z5799,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,Z6862,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z680 80),(R Z4865 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6108,Z2613,Z2613⟩,⟨Z3712,Z7121,Z3712,Z3712⟩⟩,⟨⟨Z917,(R (R (R Z5079 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5511 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2876 u103 103),Z6424,(R Z2876 u103 103),(R Z2876 u103 103)⟩,⟨Z3880,(R Z7523 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4024 u76 76),Z7608,(R u1 Z15 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R (R Z5555 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z6506,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z194,(R (R Z4304 u26 26) u90 90),Z194,Z194⟩,⟨Z1199,Z5242,Z1199,Z1199⟩,⟨Z2242,(R (R Z5682 u100 100) u109 109),Z2242,Z2242⟩,⟨(R Z3260 u128 128),Z6751,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4772 u76 76) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5351 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2446,Z5954,Z2446,Z2446⟩,⟨Z3522,Z6903,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4939 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u100 100),(R (R Z5416 u26 26) u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2697 116),(R Z6196 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3762,(R Z7217 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u84 84),Z7708,(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5149 u84 84) u109 109),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z5586 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z291,(R Z4422 u100 100),Z291,Z291⟩,⟨(R u57 Z1248 57),(R Z5287 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,(R Z5706 u100 100),Z2258,Z2258⟩,⟨Z3352,Z6802,Z3352,Z3352⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1586,(R (R Z5367 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u104 (R u80 Z2489 80) 104),Z5996,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3611,Z6988,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),Z4965,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5436,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z2813 126),(R Z6256 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3806,(R Z7254 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4230,(R Z7765 u28 28),(R u65 Z63 65)⟩,⟨(R Z1123 u94 94),(R (R Z5187 u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2175,Z5624,Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z6642,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4603,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1376,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1376,Z1376⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5779 u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3412,(R Z6839 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z621,(R Z4835 u76 76),Z621,Z621⟩,⟨(R u80 Z1649 80),(R (R Z5383 u26 26) u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6052,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7091,Z3661,Z3661⟩⟩,⟨⟨Z868,(R (R Z5065 u84 84) u109 109),Z868,Z868⟩,⟨Z1888,Z5471,Z1888,Z1888⟩,⟨Z2848,Z6386,Z2848,Z2848⟩,⟨Z3839,Z7494,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4271 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5206 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2216,(R Z5663 u100 100),Z2216,Z2216⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6721 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4706,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5335 u26 26) u90 90) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2402,Z5806,Z2402,Z2402⟩,⟨Z3489,Z6878,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4872 u76 76) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1713,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1713,Z1713⟩,⟨(R Z2635 u52 52),Z6124,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3719,(R Z7133 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z942,(R (R (R Z5083 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨(R u104 Z1952 104),(R (R Z5517 u93 93) u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6440,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3884,Z7561,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4058 u26 26) u90 90),(R Z7633 u28 28),(R u65 Z19 65)⟩,⟨Z1038,(R (R Z5119 u84 84) u109 109),Z1038,Z1038⟩,⟨(R u104 Z2070 104),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2954 121),Z6520,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,(R Z5251 u100 100),Z1205,Z1205⟩,⟨Z2246,(R Z5687 u100 100),Z2246,Z2246⟩,⟨Z3320,Z6755,Z3320,Z3320⟩⟩,⟨⟨Z493,(R Z4783 u76 76),Z493,Z493⟩,⟨Z1557,(R (R (R (R Z5355 u26 26) u90 90) u100 100) u109 109),Z1557,Z1557⟩,⟨(R Z2452 u103 103),Z5962,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3545,Z6910,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4943 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u100 100),(R Z5421 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6206,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3778,Z7226,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R Z4171 u84 84),Z7729,Z35⟩,⟨Z1082,(R Z5156 u84 84),Z1082,Z1082⟩,⟨(R Z2131 u109 109),(R Z5591 u100 100),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3020 57),Z6586,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4478 u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨Z2262,Z5741,Z2262,Z2262⟩,⟨Z3359,Z6811,Z3359,Z3359⟩⟩,⟨⟨Z550,(R (R Z4799 u76 76) u93 93),Z550,Z550⟩,⟨Z1598,(R (R Z5371 u26 26) u90 90),Z1598,Z1598⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6004,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3632,Z7040,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z828 1),(R Z5000 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,Z5442,Z1820,Z1820⟩,⟨Z2825,Z6272,Z2825,Z2825⟩,⟨Z3823,Z7268,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,Z7800,(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5194 u26 26) u90 90) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,(R Z5639 u117 117),Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z6660,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4632 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5785 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,(R Z6844 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5387 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),Z6068,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3670,Z7100,Z3670,Z3670⟩⟩,⟨⟨(R Z889 u26 26),(R Z5071 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1897,(R Z5487 u109 109),Z1897,Z1897⟩,⟨Z2856,Z6404,Z2856,Z2856⟩,⟨Z3860,Z7505,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4276 u26 26) u90 90),Z159,Z159⟩,⟨(R u71 Z1167 71),Z5221,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2224,(R (R Z5668 u100 100) u117 117),Z2224,Z2224⟩,⟨(R u126 Z3205 126),Z6734,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4738 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1449 30),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2409,(R (R Z5819 u109 109) u117 117),Z2409,Z2409⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨Z705,(R Z4883 u76 76),Z705,Z705⟩,⟨Z1726,(R (R Z5403 u26 26) u90 90),Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z6142,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,Z7146,Z3735,Z3735⟩⟩,⟨⟨Z961,(R (R (R Z5087 u26 26) u84 84) u90 90),Z961,Z961⟩,⟨Z1959,(R (R Z5522 u93 93) u100 100),Z1959,Z1959⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6460,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7577,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4122 u84 84),(R Z7648 u28 28),(R u65 Z23 65)⟩,⟨Z1047,(R (R Z5128 u84 84) u100 100),Z1047,Z1047⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5571 u93 93),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u121 Z2958 121),(R Z6536 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4342,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R Z5257 u100 100),Z1212,Z1212⟩,⟨Z2250,(R Z5693 u100 100),Z2250,Z2250⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩,⟨⟨Z514,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z514,Z514⟩,⟨Z1571,(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),Z1571,Z1571⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5976,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3572,Z6955,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4947 u26 26) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1773,(R Z5426 u93 93),Z1773,Z1773⟩,⟨Z2735,Z6220,Z2735,Z2735⟩,⟨Z3784,(R Z7238 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4191 u26 26) u90 90),(R Z7740 u28 28),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5167 u84 84) u109 109),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5595 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6602,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4500 u100 100) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),Z5311,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2269,Z5758,Z2269,Z2269⟩,⟨Z3376,Z6818,Z3376,Z3376⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4813 u76 76) u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1603 u93 93),(R (R Z5375 u26 26) u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2518 57),Z6018,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7045,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),Z5037,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5447 u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2830,Z6350,Z2830,Z2830⟩,⟨Z3827,Z7289,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4256 u26 26) u90 90),Z7819,(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R Z5198 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5646,Z2189,Z2189⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6692,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4648 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R (R (R Z5327 u26 26) u90 90) u93 93),Z1389,Z1389⟩,⟨(R u126 Z2386 126),(R Z5794 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z6853,Z3430,Z3430⟩⟩,⟨⟨Z652,(R Z4859 u76 76),Z652,Z652⟩,⟨(R u65 Z1694 65),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2599 116),Z6090,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3677,Z7110,Z3677,Z3677⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5505 u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R (R Z2872 u103 103) u117 117),(R Z6412 u28 28),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,⟨Z3864,Z7513,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4284 u26 26) u90 90) u109 109),Z163,Z163⟩,⟨(R u71 Z1174 71),(R Z5230 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,(R (R Z5672 u100 100) u109 109),Z2233,Z2233⟩,⟨Z3231,(R Z6738 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z440,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z440,Z440⟩,⟨Z1461,(R (R Z5343 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2417,(R Z5829 u109 109),Z2417,Z2417⟩,⟨Z3508,(R Z6891 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z722 7),(R Z4911 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,(R (R Z5407 u26 26) u90 90),Z1736,Z1736⟩,⟨(R u116 Z2647 116),Z6160,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3753,Z7155,Z3753,Z3753⟩⟩,⟨⟨(R Z968 u84 84),(R Z5092 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1963 104),(R (R Z5526 u93 93) u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2920 104),Z6478,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z3990 u76 76),(R Z7588 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38797 ok38797)
