import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s26517 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117009263874179096) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 117659287601196) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107586579) (lf 16107044970) (lf 6107586579) (lf 6107586579)) (node (lf 3244337) (lf 738671708655091732) (lf 3244337) (lf 3244337))) (node (node (lf 253969) (lf 7896026204447548293148) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 136347495645236) (lf 12819226791) (lf 12819226791)) (node (lf 1585320401457315872) (lf 134700107235348) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359079)) (node (node (lf 14362787986) (lf 11543085096) (lf 14362787986) (lf 14362787986)) (node (lf 1126004372998078634) (lf 8265105217603160948794) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13503521126143398363182) (lf 1103492970520854566) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 102260621656075)) (node (node (lf 14966841503) (lf 1117015860944044072) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1035940071595622476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056429) (lf 134706147213382) (lf 2056429) (lf 2056429)) (lf 3489988632))) (node (node (node (lf 1597603) (lf 15301640216) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 136350985551916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1098999269653364884) (lf 138000118136840) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3277119) (lf 8191093047033168429088) (lf 3277119) (lf 3277119))) (node (node (lf 1695919) (lf 8265006121918684200988) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 16107044916) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15369789635) (lf 1130493677161185312) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 85232590831888008332066826) (lf 864793387331960872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (node (lf 16175177905) (lf 1130514568553513002) (lf 16175177905) (lf 16175177905)) (lf 112157300195339)) (node (node (lf 123708011454623) (lf 963864884029063212) (lf 123708011454623) (lf 123708011454623)) (node (lf 182524098199620) (lf 9150593983432754987092) (lf 182524098199620) (lf 182524098199620)) (node (lf 3547567) (lf 747678904554258440) (lf 3547567) (lf 3547567)) (lf 11543085080))) (node (node (node (lf 319495) (lf 85769020833820) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1080966172666970164) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769369) (lf 138003608223752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440973) (lf 828755801064947750) (lf 3440973) (lf 3440973))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8486457137089800208438) (lf 12282388627) (lf 12282388627)) (node (lf 13208400242012121219110) (lf 1103473179177041956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771235328024)) (node (node (lf 2214830101) (lf 1080969471201902632) (lf 2214830101) (lf 2214830101)) (node (lf 864796144299327662) (lf 8855401031261475225664) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 2023635) (lf 1130534360165761072) (lf 2023635) (lf 2023635)) (lf 737291)) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 123159664394326) (lf 7449731143) (lf 7449731143)) (node (lf 3293455) (lf 12348751880) (lf 3293455) (lf 3293455)) (lf 954863182198259736))) (node (node (node (lf 1663115) (lf 864776894657495068) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1117004865827602484) (lf 3288719399) (lf 3288719399)) (node (lf 53332690034775) (lf 1130514566540247052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473755) (lf 999910174259494982) (lf 3473755) (lf 3473755))) (node (node (lf 46732801187861) (lf 1035913683316555804) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308727) (lf 12214681654) (lf 12819308727) (lf 12819308727)) (node (lf 1630363545429098570) (lf 1103503965503078436) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94565113888779)) (node (node (lf 1302559) (lf 1117009263874179112) (lf 1302559) (lf 1302559)) (node (lf 106115221553312) (lf 126456722931776) (lf 106115221553312) (lf 106115221553312)) (node (lf 7986667575) (lf 138001460543550) (lf 7986667575) (lf 7986667575)) (lf 85764591550488)) (node (node (lf 125905692565637) (lf 105564659515436) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679505) (lf 16643981402) (lf 1679505) (lf 1679505)) (node (lf 3162407) (lf 6051225687487578062860) (lf 3162407) (lf 3162407)) (lf 105560230330392)))) (node (node (node (node (lf 286739) (lf 1026938369496236056) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 11543461932) (lf 126456052433063) (lf 126456052433063)) (node (lf 14430134467) (lf 137998104625160) (lf 14430134467) (lf 14430134467)) (node (lf 3391797) (lf 7010510426915794632724) (lf 3391797) (lf 3391797))) (node (node (lf 647199) (lf 819740901202378780) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1080987063388209204) (lf 1450033) (lf 1450033)) (node (lf 123709958095008) (lf 1130494776270176282) (lf 123709958095008) (lf 123709958095008)) (lf 3359083)) (node (node (lf 48930482233365) (lf 123151745187880) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227823600260169882) (lf 1035930175722438714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080995317645164718) (lf 1103503965637296166) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 102261695397899)) (node (node (lf 35736342732825) (lf 15301640232) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 1941725) (lf 1130525565817438282) (lf 1941725) (lf 1941725)) (lf 7113867288))) (node (node (node (lf 2483101701) (lf 868376) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649251) (lf 954863182198259764) (lf 102816082649251) (lf 102816082649251)) (node (lf 12618104422856315822162) (lf 16845832200) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195205) (lf 101165807894560) (lf 3195205) (lf 3195205))) (node (node (lf 2214731789) (lf 8855301932278463594524) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 7822284278442500816950) (lf 132504104607917) (lf 132504104607917)) (node (lf 1035953273856082082) (lf 1103478676466827296) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3252619)) (node (node (lf 102814874558611) (lf 1035930175722176552) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935570990) (lf 7896161332227578953792) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 974899) (lf 1103512761998884906) (lf 974899) (lf 974899)) (lf 116555346771979)) (node (node (lf 864779649745649808) (lf 1080958476085526572) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14832738507) (lf 1035944469642133588) (lf 14832738507) (lf 14832738507)) (node (lf 3260681) (lf 720660604922314760) (lf 3260681) (lf 3260681)) (lf 116553870114840))) (node (node (node (lf 9739988966106397196292) (lf 6715389547731715719196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 954868679756480564) (lf 130303739125925) (lf 130303739125925)) (node (lf 1558297154224275530) (lf 1130484879725854732) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391829) (lf 101166210383910) (lf 3391829) (lf 3391829))) (node (node (lf 14161191059) (lf 963856089278496796) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 8486466144289054965814) (lf 3557187605) (lf 3557187605)) (node (lf 16040911015) (lf 1103478676735262756) (lf 16040911015) (lf 16040911015)) (lf 94560953106443)) (node (node (lf 86322065875085) (lf 112156226453544) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 105560230543424) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859795) (lf 16443179078) (lf 1859795) (lf 1859795)) (lf 125351439925259)) (node (node (lf 12013887651) (lf 8486340038001930223660) (lf 12013887651) (lf 12013887651)) (node (lf 1958095) (lf 126458199326806) (lf 1958095) (lf 1958095)) (node (lf 3227925) (lf 6051198665889813790732) (lf 3227925) (lf 3227925)) (lf 100062672109592))) (node (node (node (lf 81000833945388945089052676) (lf 85767947190300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1008922871206674484) (lf 4228243499) (lf 4228243499)) (node (lf 12913153249393488019486) (lf 1130488178797658132) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342687)) (node (node (lf 117108525670547) (lf 10469851164) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 7822284280641524072506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175177933) (lf 1103475378334548006) (lf 16175177933) (lf 16175177933)) (lf 11543863340)) (node (node (lf 4228112411) (lf 1026938369496236072) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 7896161338824648720460) (lf 5033746499) (lf 5033746499)) (node (lf 16577781975) (lf 1130525565012131902) (lf 16577781975) (lf 16577781975)) (lf 837755296490422296)) (node (node (lf 125355399856260) (lf 8265096202707324796972) (lf 125355399856260) (lf 125355399856260)) (node (lf 1974497) (lf 8855473106447699329120) (lf 1974497) (lf 1974497)) (node (lf 3309863) (lf 6125039685380314759180) (lf 3309863) (lf 3309863)) (lf 954875276826345496)))) (node (node (node (node (lf 1138821) (lf 14362001432) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 8855464070661142249516) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734814781461) (lf 137999044263944) (lf 46734814781461) (lf 46734814781461)) (node (lf 3359031) (lf 8191147083631627206676) (lf 3359031) (lf 3359031))) (node (node (lf 1302673) (lf 7822257242551085383708) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 1080989262411497524) (lf 62125695672361) (lf 62125695672361)) (node (lf 6778806339) (lf 1130507970409906202) (lf 6778806339) (lf 6778806339)) (lf 3506539)) (node (node (lf 1269787) (lf 136347495333928) (lf 1269787) (lf 1269787)) (node (lf 483357) (lf 123157785346106) (lf 483357) (lf 483357)) (node (lf 1974385) (lf 1130500274902138922) (lf 1974385) (lf 1974385)) (lf 105560230330375)) (node (node (lf 35736342700049) (lf 136347495776296) (lf 35736342700049) (lf 35736342700049)) (node (lf 99739700883462732043010058) (lf 8486466160781729382484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3195139) (lf 134706147213400) (lf 3195139) (lf 3195139)) (lf 864785690750451736))) (node (node (node (lf 4630618117) (lf 85765396955164) (lf 4630618117) (lf 4630618117)) (node (lf 837764100167843978) (lf 100062672109620) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526426882133) (lf 16844881928) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260743) (lf 7010528450110397169700) (lf 3260743) (lf 3260743))) (node (node (lf 3288604689) (lf 112160655638556) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880044) (lf 8486367065097252634678) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1603336999258325028) (lf 1130507970812559392) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 837755303000948874) (lf 918839882200645672) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405495) (lf 954868681233039424) (lf 106115691405495) (lf 106115691405495)) (node (lf 1666396739890462770) (lf 134701986119728) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008923973604081750)) (node (node (lf 1008911880453062800) (lf 7084369473998944649260) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14832738445) (lf 1117009263874359380) (lf 14832738445) (lf 14832738445)) (node (lf 3195149) (lf 909817289648668680) (lf 3195149) (lf 3195149)) (lf 125351036878872))) (node (node (node (lf 1138699) (lf 8412490002516081475612) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1035933474257109044) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3359063) (lf 999900283486847014) (lf 3359063) (lf 3359063))) (node (node (lf 14161240211) (lf 1080949679992815644) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 8486511180285328752694) (lf 34638307680295) (lf 34638307680295)) (node (lf 1892581) (lf 1103486373316771876) (lf 1892581) (lf 1892581)) (lf 126450682626059)) (node (node (lf 121506840682645) (lf 1117004865827602472) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040053) (lf 16443179096) (lf 2040053) (lf 2040053)) (lf 126450951569415)) (node (node (lf 29139809902627) (lf 102266124582956) (lf 29139809902627) (lf 29139809902627)) (node (lf 1695949) (lf 1035951066443415642) (lf 1695949) (lf 1695949)) (node (lf 3244315) (lf 828743704692031500) (lf 3244315) (lf 3244315)) (lf 963872580610506776))) (node (node (node (lf 112710479093893) (lf 85769020932124) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 1080980466318344244) (lf 7449600047) (lf 7449600047)) (node (lf 1008928926440472734) (lf 1130494775867523092) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490145)) (node (node (lf 116558702747794) (lf 837764092583575592) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 864793390150582330) (lf 16644513974) (lf 16644513974)) (node (lf 15906480301) (lf 134702523793446) (lf 15906480301) (lf 15906480301)) (lf 125351036878859)) (node (node (lf 1319071) (lf 14362001448) (lf 1319071) (lf 1319071)) (node (lf 55530505150531) (lf 8265105227498765598796) (lf 55530505150531) (lf 55530505150531)) (node (lf 2039929) (lf 138003608223812) (lf 2039929) (lf 2039929)) (lf 85767946993688)) (node (node (lf 56628540203047) (lf 8855392013067104190508) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 131956428636256) (lf 1728595) (lf 1728595)) (node (lf 3522857) (lf 101164465717260) (lf 3522857) (lf 3522857)) (lf 13690830872)))) (node (node (node (node (lf 1204363) (lf 123152416636952) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 1080958476085968940) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531270608053633044) (lf 137999715434504) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3309885) (lf 6125039693076896153626) (lf 3309885) (lf 3309885))) (node (node (lf 1433739) (lf 8855274910680699322396) (lf 1433739) (lf 1433739)) (node (lf 62125695639569) (lf 15435874356) (lf 62125695639569) (lf 62125695639569)) (node (lf 6913024035) (lf 137999044771866) (lf 6913024035) (lf 6913024035)) (lf 3408241)) (node (node (lf 50031738724379) (lf 963870381587218472) (lf 50031738724379) (lf 50031738724379)) (node (lf 434221) (lf 8855473085556978401338) (lf 434221) (lf 434221)) (node (lf 1974511) (lf 138000118349866) (lf 1974511) (lf 1974511)) (lf 954875276826345479)) (node (node (lf 87046200935750735069642768) (lf 819749693805723692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112163810721930) (lf 14227816532) (lf 112163810721930) (lf 112163810721930)) (node (lf 3318163) (lf 720652908340805640) (lf 3318163) (lf 3318163)) (lf 1026915279751708696))) (node (node (node (lf 11074117765) (lf 963856087935942684) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 954865381221548084) (lf 3288703019) (lf 3288703019)) (node (lf 66526426882073) (lf 138002265882632) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195211) (lf 792723700276658212) (lf 3195211) (lf 3195211))) (node (node (lf 11879587985) (lf 8486457122796149047324) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8265060179407863906358) (lf 1466419) (lf 1466419)) (node (lf 1099008066820260004) (lf 1130514567882424352) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3187075)) (node (node (lf 18143888236557) (lf 1008911876090232872) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 8265105220901695832128) (lf 106115691372703) (lf 106115691372703)) (node (lf 2007251) (lf 134701986283568) (lf 2007251) (lf 2007251)) (lf 126453166162010)) (node (node (lf 2886000675) (lf 8264961094718503436332) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 14362034262) (lf 5302214727) (lf 5302214727)) (node (lf 3162383) (lf 91265370996744) (lf 3162383) (lf 3162383)) (lf 136347495333912))) (node (node (node (lf 614411) (lf 9150359765465805717532) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 12885426228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832803997) (lf 138001058463756) (lf 14832803997) (lf 14832803997)) (node (lf 3277145) (lf 12348751940) (lf 3277145) (lf 3277145))) (node (node (lf 29139004497941) (lf 9150593952646429409308) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396180759362289702) (lf 123157516910646) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 2040037) (lf 137999715713060) (lf 2040037) (lf 2040037)) (lf 94567328546860)) (node (node (lf 990879889489084564) (lf 1008922871206674472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115288670369) (lf 8486529200181396406336) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121147479) (lf 134706147819630) (lf 8121147479) (lf 8121147479)) (lf 868359)) (node (node (lf 55528894308389) (lf 8412580083304722071596) (lf 55528894308389) (lf 55528894308389)) (node (lf 1974479) (lf 126450951569498) (lf 1974479) (lf 1974479)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785)) (lf 963875879145439256))) (node (node (node (lf 7526974222789667537028) (lf 6863008536317934354460) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 1035945568885194804) (lf 16040468655) (lf 16040468655)) (node (lf 122609909481630) (lf 138001058529300) (lf 122609909481630) (lf 122609909481630)) (lf 3424613)) (node (node (lf 14429905043) (lf 1008900880973791272) (lf 14429905043) (lf 14429905043)) (node (lf 4228341787) (lf 112162668904506) (lf 4228341787) (lf 4228341787)) (node (lf 62129856929871) (lf 134701315031078) (lf 62129856929871) (lf 62129856929871)) (lf 1138740)) (node (node (lf 12819095707) (lf 737320) (lf 12819095707) (lf 12819095707)) (node (lf 11953940561512599404548) (lf 112157300310092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 25233924184) (lf 16442392646) (lf 25233924184) (lf 25233924184)) (lf 85769020735512)) (node (node (lf 88859811120685952419553286) (lf 8412679162496524402732) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933395) (lf 131956697071716) (lf 5704933395) (lf 5704933395)) (node (lf 3260715) (lf 6125039689778361270292) (lf 3260715) (lf 3260715)) (lf 1026937269984591896))))) (node (node (node (node (node (lf 286725) (lf 14227767320) (lf 286725) (lf 286725)) (node (lf 100067236438178) (lf 1035922479141044268) (lf 100067236438178) (lf 100067236438178)) (node (lf 14430150867) (lf 16643981418) (lf 14430150867) (lf 14430150867)) (node (lf 3260721) (lf 8191093040436098662420) (lf 3260721) (lf 3260721))) (node (node (lf 385041) (lf 819740900128636956) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 737332) (lf 16040452263) (lf 16040452263)) (node (lf 193520556769312) (lf 1130534358286712852) (lf 193520556769312) (lf 193520556769312)) (lf 3408231)) (node (node (lf 14362787998) (lf 102258474123304) (lf 14362787998) (lf 14362787998)) (node (lf 1126004372998078618) (lf 963872581952913466) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13503516619794991923246) (lf 1130514568285077542) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 102263910252602)) (node (node (lf 1318945) (lf 15033172008) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 126457528238156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056413) (lf 138004682096710) (lf 2056413) (lf 2056413)) (lf 105557411561496))) (node (node (node (lf 873787397950750852) (lf 126450951569432) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 837769590141796404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 134155184283796) (lf 134701985955848) (lf 134155184283796) (lf 134155184283796)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935))) (node (node (lf 927837191354318986) (lf 8412580074508629049372) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106114751783085) (lf 16643981364) (lf 106114751783085) (lf 106114751783085)) (node (lf 15369789603) (lf 1103473178908606496) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 85232590957989897477251082) (lf 954865381221548072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 136351925076026) (lf 35738356244535) (lf 35738356244535)) (node (lf 1974449) (lf 138000118513706) (lf 1974449) (lf 1974449)) (lf 963886877818667092)) (node (node (lf 106113677893777) (lf 1026915279751774252) (lf 106113677893777) (lf 106113677893777)) (node (lf 182524098199564) (lf 123159530176596) (lf 182524098199564) (lf 182524098199564)) (node (lf 3178761) (lf 792714901499052040) (lf 3178761) (lf 3178761)) (lf 100059182432280))) (node (node (node (lf 581639) (lf 1080949679992406044) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1116994970222805044) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691792317210438565912) (lf 134706147213320) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3457357) (lf 828759099599880230) (lf 3457357) (lf 3457357))) (node (node (lf 1220755) (lf 963856088204754972) (lf 1220755) (lf 1220755)) (node (lf 12550824099) (lf 954863183674900534) (lf 12550824099) (lf 12550824099)) (node (lf 16040911075) (lf 1130494776941264932) (lf 16040911075) (lf 16040911075)) (lf 196619)) (node (node (lf 88521223397525) (lf 12885426216) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299327646) (lf 9150548936441364922432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056419) (lf 134702926594110) (lf 2056419) (lf 2056419)) (lf 1138778)) (node (node (lf 11476983971) (lf 7896044227642150830124) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 9150611998930776129622) (lf 7449862223) (lf 7449862223)) (node (lf 3326223) (lf 122052099637256) (lf 3326223) (lf 3326223)) (lf 100061598367768))) (node (node (node (lf 1155085) (lf 918820090991247388) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 13690830900) (lf 4228259887) (lf 4228259887)) (node (lf 53332690034719) (lf 134699570364428) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490139) (lf 1071967769371164742) (lf 3490139) (lf 3490139))) (node (node (lf 46732801122309) (lf 8855473069064303984668) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639143) (lf 131953610063926) (lf 12416639143) (lf 12416639143)) (node (lf 1630363545429098538) (lf 1130525563267301412) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567328989228)) (node (node (lf 2214846491) (lf 14227767336) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 12885770304) (lf 1597507) (lf 1597507)) (node (lf 16712130791) (lf 1130514569895690302) (lf 16712130791) (lf 16712130791)) (lf 774704900767711256)) (node (node (lf 94569074278532) (lf 8855355984270085161004) (lf 94569074278532) (lf 94569074278532)) (node (lf 16175079629) (lf 9150612004428334268512) (lf 16175079629) (lf 16175079629)) (node (lf 3211559) (lf 6125012663782550487052) (lf 3211559) (lf 3211559)) (lf 1080969471201902616)))) (node (node (node (node (lf 548883) (lf 1035945568885194776) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 9150593961442522431532) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430134419) (lf 134700106678280) (lf 14430134419) (lf 14430134419)) (node (lf 3473717) (lf 747678907909849108) (lf 3473717) (lf 3473717))) (node (node (lf 647215) (lf 8855256896282189807644) (lf 647215) (lf 647215)) (node (lf 62125695688745) (lf 1117015860944044084) (lf 62125695688745) (lf 62125695688745)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 48929945329673) (lf 126450682724392) (lf 48929945329673) (lf 48929945329673)) (node (lf 532539) (lf 102261695660090) (lf 532539) (lf 532539)) (node (lf 131957436039342) (lf 1130525563401519142) (lf 131957436039342) (lf 131957436039342)) (lf 1080966172666970119)) (node (node (lf 53328528777241) (lf 126450951569448) (lf 53328528777241) (lf 53328528777241)) (node (lf 50032947060803) (lf 963886874530332756) (lf 50032947060803) (lf 50032947060803)) (node (lf 137455329968348) (lf 1130534361910591562) (lf 137455329968348) (lf 137455329968348)) (lf 327704))) (node (node (node (lf 4630585349) (lf 16107044888) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 100061598367796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16577716439) (lf 134702925594632) (lf 16577716439) (lf 16577716439)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439))) (node (node (lf 3288473613) (lf 9150449837458353291292) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 7896071254737473241142) (lf 132503030833297) (lf 132503030833297)) (node (lf 1876069) (lf 1130500274231050272) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 6862900449933387776138) (lf 102261695397928) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 8265096213702441074752) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091)) (lf 1117009265149542484)) (node (node (lf 1008894837821505680) (lf 1116987273641361452) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15906480331) (lf 8855473099850629562452) (lf 15906480331) (lf 15906480331)) (node (lf 3293449) (lf 101165807435784) (lf 3293449) (lf 3293449)) (lf 117653515960344))) (node (node (node (lf 9740061023700435124228) (lf 6862963500321660567580) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 963875879145439284) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224275482) (lf 1130488178260787212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424597) (lf 101166210400294) (lf 3424597) (lf 3424597))) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 3557072917) (lf 117659958689846) (lf 3557072917) (lf 3557072917)) (node (lf 16577781927) (lf 1130500274499485732) (lf 16577781927) (lf 16577781927)) (lf 105557411561479)) (node (node (lf 121506572230805) (lf 1008918473160097832) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1080969471202115648) (lf 1581121) (lf 1581121)) (node (lf 1859763) (lf 16845832262) (lf 1859763) (lf 1859763)) (lf 1080989262411497483)) (node (node (lf 15235113123) (lf 837764095804915756) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 14362165334) (lf 14966972619) (lf 14966972619)) (node (lf 3490073) (lf 6124985642184786214924) (lf 3490073) (lf 3490073)) (lf 1080963973643681816))) (node (node (node (lf 81000834017446539126980612) (lf 1008892084880834588) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1026937269984591924) (lf 7449468971) (lf 7449468971)) (node (lf 12913148743045081579550) (lf 1103469879568367636) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375457)) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 864793389076840506) (lf 136902151184567) (lf 136902151184567)) (node (lf 16175177901) (lf 1130496976098770982) (lf 16175177901) (lf 16175177901)) (lf 102263909990452)) (node (node (lf 6375596059) (lf 1035945568885194792) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 16577781943) (lf 1130534361105285182) (lf 16577781943) (lf 16577781943)) (lf 864776894657298456)) (node (node (lf 125355869642884) (lf 8412670155297269645356) (lf 125355869642884) (lf 125355869642884)) (node (lf 1843345) (lf 126458870415456) (lf 1843345) (lf 1843345)) (node (lf 3326247) (lf 828750301761896460) (lf 3326247) (lf 3326247)) (lf 1008918473160097816)))) (node (node (node (node (lf 1204357) (lf 737304) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9150611975841031946284) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 134700912082952) (lf 48933972254741) (lf 48933972254741)) (node (lf 3408183) (lf 101165002588180) (lf 3408183) (lf 3408183))) (node (node (lf 1433745) (lf 7896044218846057807900) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 1117018059967332404) (lf 62126769446957) (lf 62126769446957)) (node (lf 6778806307) (lf 137999044608026) (lf 6778806307) (lf 6778806307)) (lf 3285391)) (node (node (lf 50029859676187) (lf 426024) (lf 50029859676187) (lf 50029859676187)) (node (lf 532533) (lf 8486529196882861523002) (lf 532533) (lf 532533)) (node (lf 24696987758) (lf 138001058709546) (lf 24696987758) (lf 24696987758)) (lf 105560230330379)) (node (node (lf 53328528744465) (lf 868392) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3227907) (lf 1130534363252768862) (lf 3227907) (lf 3227907)) (lf 954857684640038936))) (node (node (node (lf 4630683653) (lf 837755296490520604) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 1080963973643681844) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106603545) (lf 16442245128) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293511) (lf 828759099465662500) (lf 3293511) (lf 3293511))) (node (node (lf 10805715085) (lf 7896161312436369653788) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 864791191127326774) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 195719848296484) (lf 134700912377888) (lf 195719848296484) (lf 195719848296484)) (lf 3473785)) (node (node (lf 837756402512576650) (lf 954868679756480552) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405487) (lf 8855392024062220468288) (lf 106115691405487) (lf 106115691405487)) (node (lf 2023669) (lf 134701986136112) (lf 2023669) (lf 2023669)) (lf 117654858416139)) (node (node (lf 1335331) (lf 7527091331768779194412) (lf 1335331) (lf 1335331)) (node (lf 15906480269) (lf 14227947604) (lf 15906480269) (lf 15906480269)) (node (lf 3244301) (lf 90165859352584) (lf 3244301) (lf 3244301)) (lf 126450682724376))) (node (node (node (lf 106507) (lf 8486276978811053899804) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 105560230330420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101305037) (lf 1130496974353940492) (lf 15101305037) (lf 15101305037)) (node (lf 3424599) (lf 1071957877524906022) (lf 3424599) (lf 3424599))) (node (node (lf 1220629) (lf 10469720092) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 1008906379203444790) (lf 65425170161703) (lf 65425170161703)) (node (lf 1974503) (lf 1130507971080994852) (lf 1974503) (lf 1974503)) (lf 9329000488)) (node (node (lf 121506840682637) (lf 13690830888) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 1008911876761583680) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007269) (lf 16845832280) (lf 2007269) (lf 2007269)) (lf 15435874311)) (node (node (lf 55528894275619) (lf 7822284272944942678060) (lf 55528894275619) (lf 55528894275619)) (node (lf 15101190349) (lf 123152416637018) (lf 15101190349) (lf 15101190349)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083)) (lf 1008908577555300376))) (node (node (node (lf 112711552835717) (lf 1080949679992504348) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 1117009263874179124) (lf 11879702699) (lf 11879702699)) (node (lf 123160269340830) (lf 1130496974890811412) (lf 123160269340830) (lf 123160269340830)) (lf 3514795)) (node (node (lf 116558232961156) (lf 864785690750451752) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 8855301948771138011194) (lf 136352328261814) (lf 136352328261814)) (node (lf 1080994217999302828) (lf 138001058676774) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 126453166161972)) (node (node (lf 12819112095) (lf 123151745499176) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 9150548943038434689100) (lf 55531042086981) (lf 55531042086981)) (node (lf 206716307161176) (lf 134706147213380) (lf 206716307161176) (lf 206716307161176)) (lf 1008892084880637976)) (node (node (lf 88858040197222780681601030) (lf 9150539918246993887276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 136354475212896) (lf 5839167571) (lf 5839167571)) (node (lf 3162411) (lf 6051225691885624573972) (lf 3162411) (lf 3162411)) (lf 963886874261880856)))) (node (node (node (node (lf 1335435) (lf 1080987063388209176) (lf 1335435) (lf 1335435)) (node (lf 32438747488291) (lf 1116987273641803820) (lf 32438747488291) (lf 32438747488291)) (node (lf 1531272257522401300) (lf 134701314785288) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162431) (lf 828753601236353050) (lf 3162431) (lf 3162431))) (node (node (lf 1695883) (lf 102265050841116) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 131948912394292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7181459523) (lf 1130525562596212762) (lf 7181459523) (lf 7181459523)) (lf 3441009)) (node (node (lf 50031738740763) (lf 1008906378532012072) (lf 50031738740763) (lf 50031738740763)) (node (lf 434205) (lf 126456320278586) (lf 434205) (lf 434205)) (node (lf 16175194289) (lf 134701583482922) (lf 16175194289) (lf 16175194289)) (lf 954875276826345483)) (node (node (lf 87046201075363972919820304) (lf 837764092583641132) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113263322349706) (lf 8412724220483030745172) (lf 113263322349706) (lf 113263322349706)) (node (lf 3326211) (lf 693635708220506120) (lf 3326211) (lf 3326211)) (lf 1035922479140667416))) (node (node (node (lf 11074183301) (lf 1008892084880736284) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1026922976333217844) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 16442392584) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260747) (lf 101166076166180) (lf 3260747) (lf 3260747))) (node (node (lf 1319057) (lf 954848890023739420) (lf 1319057) (lf 1319057)) (node (lf 3691421747) (lf 8486421108292781178934) (lf 3691421747) (lf 3691421747)) (node (lf 1892455) (lf 134700912541728) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 15944730714125) (lf 1026926274868150312) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 8412679173491640680512) (lf 105015911309487) (lf 105015911309487)) (node (lf 2007219) (lf 1103503966308384816) (lf 2007219) (lf 2007219)) (lf 7114276875)) (node (node (lf 11208532131) (lf 8412535047308448284716) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 3211535) (lf 101166881308680) (lf 3211535) (lf 3211535)) (lf 426008))) (node (node (node (lf 1155211) (lf 94568469331996) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 1008918473160097844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832738461) (lf 1130507969470382092) (lf 14832738461) (lf 14832738461)) (node (lf 3359067) (lf 111063023157322) (lf 3359067) (lf 3359067))) (node (node (lf 46731190542357) (lf 123155772080156) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040049) (lf 1103492970386636836) (lf 2040049) (lf 2040049)) (lf 837764098019508268)) (node (node (lf 990879889489084556) (lf 1026937269984591912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272048) (lf 1026926275271098432) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121147447) (lf 138004682702958) (lf 8121147447) (lf 8121147447)) (lf 868363)) (node (node (lf 55528894341157) (lf 864785693569187884) (lf 55528894341157) (lf 55528894341157)) (node (lf 16175079631) (lf 15435874394) (lf 16175079631) (lf 16175079631)) (node (lf 3211553) (lf 666609716570521612) (lf 3211553) (lf 3211553)) (lf 1008911876090232856))) (node (node (node (lf 7527046280383705464964) (lf 7084369465202851627036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1117010363385823284) (lf 11745452199) (lf 11745452199)) (node (lf 1843297) (lf 1103486372243030036) (lf 1843297) (lf 1843297)) (lf 3457381)) (node (node (lf 14429905055) (lf 94565113888808) (lf 14429905055) (lf 14429905055)) (node (lf 3959775259) (lf 7896161328929044070458) (lf 3959775259) (lf 3959775259)) (node (lf 62129856929839) (lf 137999849914406) (lf 62129856929839) (lf 62129856929839)) (lf 12214255623)) (node (node (lf 14966579355) (lf 1026943867054456872) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910645915652) (lf 9150593979034708475980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712130745) (lf 16845045830) (lf 16712130745) (lf 16712130745)) (lf 1116978477548142616)) (node (node (lf 88859811120685952352403462) (lf 963864885371519020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 136354743648356) (lf 6107619411) (lf 6107619411)) (node (lf 3309867) (lf 6125057704176870785044) (lf 3309867) (lf 3309867)) (lf 1035944469373550616))))) (node (node (node (node (node (lf 548869) (lf 117653784674328) (lf 548869) (lf 548869)) (node (lf 126455515504802) (lf 1080958476085837868) (lf 126455515504802) (lf 126455515504802)) (node (lf 14295916739) (lf 136355548954736) (lf 14295916739) (lf 14295916739)) (node (lf 3309873) (lf 6494001592850987663380) (lf 3309873) (lf 3309873))) (node (node (lf 647185) (lf 8264961085922410414108) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1026943867054456884) (lf 16040583343) (lf 16040583343)) (node (lf 15101321377) (lf 1130491477735243802) (lf 15101321377) (lf 15101321377)) (lf 3424615)) (node (node (lf 117659959279762) (lf 105557411659816) (lf 117659959279762) (lf 117659959279762)) (node (lf 1126004372998013082) (lf 9150548933142830039098) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131957436235982) (lf 134701315194918) (lf 131957436235982) (lf 131957436235982)) (lf 1026922976333217803)) (node (node (lf 35736342749213) (lf 1035953265466703912) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736550504854511622) (lf 13691076684) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2007277) (lf 134703731114058) (lf 2007277) (lf 2007277)) (lf 123151745089560))) (node (node (node (lf 872488965) (lf 1080990361923141656) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 864791188308672564) (lf 102816082665643) (lf 102816082665643)) (node (lf 1761367) (lf 138000520839176) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 101165807730720) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 8486367050803601473564) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 7084387493895012302902) (lf 132504104607919) (lf 132504104607919)) (node (lf 15504007363) (lf 1130494776672829472) (lf 15504007363) (lf 15504007363)) (lf 3424627)) (node (node (lf 85232590957989897410068490) (lf 963872580610506792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 8486421113790339317824) (lf 35738356244511) (lf 35738356244511)) (node (lf 974947) (lf 1103503965905731626) (lf 974947) (lf 974947)) (lf 1008922874092453972)) (node (node (lf 123708011454621) (lf 1035922479140732972) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495237412451287052) (lf 9150611997831264501844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3211529) (lf 855765297221763080) (lf 3211529) (lf 3211529)) (lf 105557411659800))) (node (node (node (lf 22541666230281) (lf 10469310492) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577771) (lf 12482723892) (lf 130304007577771) (lf 130304007577771)) (node (lf 12691900403601495457816) (lf 138004682096648) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3490125) (lf 792724799788285990) (lf 3490125) (lf 3490125))) (node (node (lf 10403094675) (lf 8265105201110486532124) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 8855392018564662329398) (lf 12550824083) (lf 12550824083)) (node (lf 15504007335) (lf 1103475378200330276) (lf 15504007335) (lf 15504007335)) (lf 85769020735495)) (node (node (lf 88521223397517) (lf 954875276826345512) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299262110) (lf 117660629778496) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2056403) (lf 138001461477438) (lf 2056403) (lf 2056403)) (lf 123152416636939)) (node (node (lf 12013854883) (lf 837764094731173932) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 125358687682646) (lf 1695947) (lf 1695947)) (node (lf 3178773) (lf 5682263784414951669772) (lf 3178773) (lf 3178773)) (lf 1008906378532012056))) (node (node (node (lf 42334217805837) (lf 954848888547082268) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 963886874261880884) (lf 7449485359) (lf 7449485359)) (node (lf 105784551419033653416149022) (lf 1130525561656688652) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277151) (lf 1071978764487606342) (lf 3277151) (lf 3277151))) (node (node (lf 83417800140907063963435012) (lf 126454307012636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819292339) (lf 136351656640566) (lf 12819292339) (lf 12819292339)) (node (lf 1630361895557480490) (lf 1103512761596231716) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11543085063)) (node (node (lf 4228128799) (lf 117653784674344) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 131954281152576) (lf 4765294659) (lf 4765294659)) (node (lf 16712130775) (lf 134702925807678) (lf 16712130775) (lf 16712130775)) (lf 85765396856856)) (node (node (lf 125355869642914) (lf 9150503889449974857772) (lf 125355869642914) (lf 125355869642914)) (node (lf 15101173905) (lf 125359358771296) (lf 15101173905) (lf 15101173905)) (node (lf 3227943) (lf 7453178237092054122508) (lf 3227943) (lf 3227943)) (lf 1116998268757737496)))) (node (node (node (node (lf 548899) (lf 117654858416152) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 123156845821996) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 137998641561608) (lf 1744981) (lf 1744981)) (node (lf 3506485) (lf 8191102047635353419796) (lf 3506485) (lf 3506485))) (node (node (lf 81605370723245044590002182) (lf 100066027552796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 15033172020) (lf 35737416605737) (lf 35737416605737)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 48930482233353) (lf 7113965608) (lf 48930482233353) (lf 48930482233353)) (node (lf 483381) (lf 12482986042) (lf 483381) (lf 483381)) (node (lf 1080995317645164718) (lf 1103512761730449446) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 12482723851)) (node (node (lf 53328528777233) (lf 15435874344) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979623499) (lf 8265105231896812109908) (lf 58829979623499) (lf 58829979623499)) (node (lf 3162371) (lf 134705073340504) (lf 3162371) (lf 3162371)) (lf 94561490010136))) (node (node (node (lf 1409392645) (lf 16643981336) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 1008906378532012084) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 135254830145746) (lf 138001460477960) (lf 135254830145746) (lf 135254830145746)) (node (lf 3211591) (lf 747687704002871332) (lf 3211591) (lf 3211591))) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 8265006136212335362102) (lf 132504104607889) (lf 132504104607889)) (node (lf 195719848542276) (lf 134702523744288) (lf 195719848542276) (lf 195719848542276)) (lf 3408249)) (node (node (lf 711654513434574986) (lf 1080966172666970152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11732417495893667069982) (lf 8412670166292385923136) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 811059) (lf 134702523875376) (lf 811059) (lf 811059)) (lf 14227767303)) (node (node (lf 1008911880453079196) (lf 11543150636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13758980237) (lf 126458065109076) (lf 13758980237) (lf 13758980237)) (node (lf 3326217) (lf 101166075904008) (lf 3326217) (lf 3326217)) (lf 6040223768))) (node (node (node (lf 9740061028098481635332) (lf 7084324429206577840156) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577765) (lf 1008911876090232884) (lf 130304007577765) (lf 130304007577765)) (node (lf 1558297154224209946) (lf 1130491476795719692) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473749) (lf 909828290939273254) (lf 3473749) (lf 3473749))) (node (node (lf 1466515) (lf 1035913683048022044) (lf 1466515) (lf 1466515)) (node (lf 1387137825643986964) (lf 1008906378532306998) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108016365720846502) (lf 134702523777060) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 105557411561483)) (node (node (lf 121506572230797) (lf 1026932871938015272) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592305) (lf 12885639232) (lf 4362592305) (lf 4362592305)) (node (lf 1728691) (lf 134703731900490) (lf 1728691) (lf 1728691)) (lf 15301640199)) (node (node (lf 8338730055520019054755) (lf 8855274919476792344620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 131955757547606) (lf 16040714443) (lf 16040714443)) (node (lf 3162395) (lf 6272559594774731063308) (lf 3162395) (lf 3162395)) (lf 12214255640))) (node (node (node (lf 112710479126669) (lf 1026906483658752028) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1035944469373550644) (lf 4228243495) (lf 4228243495)) (node (lf 123710025162911) (lf 1103472078591655956) (lf 123710025162911) (lf 123710025162911)) (lf 3408225)) (node (node (lf 85771907383428) (lf 136349911810076) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 8412580091001303466042) (lf 12886417590) (lf 12886417590)) (node (lf 15906676941) (lf 1103478676869480486) (lf 15906676941) (lf 15906676941)) (lf 116553870114827)) (node (node (lf 6375858207) (lf 117654858416168) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 9150539935839179931724) (lf 15235375299) (lf 15235375299)) (node (lf 16577650871) (lf 16442392644) (lf 16577650871) (lf 16577650871)) (lf 954848888546885656)) (node (node (lf 1368103) (lf 8486457131592242069548) (lf 1368103) (lf 1368103)) (node (lf 1974417) (lf 1080987063388291168) (lf 1974417) (lf 1974417)) (node (lf 3408169) (lf 828752500785184780) (lf 3408169) (lf 3408169)) (lf 112157300195352)))) (node (node (node (node (lf 1335429) (lf 1026943867054456856) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 125355869110316) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531272257522516036) (lf 137999446966280) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3473719) (lf 999880487445659668) (lf 3473719) (lf 3473719))) (node (node (lf 1695889) (lf 8486340029205837201436) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 15301640244) (lf 35737416572945) (lf 35737416572945)) (node (lf 7181492323) (lf 137999044624410) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 32437539397651) (lf 864791188308672552) (lf 32437539397651) (lf 32437539397651)) (node (lf 532525) (lf 125356808634426) (lf 532525) (lf 532525)) (node (lf 202317723713584) (lf 1130507971483648042) (lf 202317723713584) (lf 202317723713584)) (lf 12885426183)) (node (node (lf 53330676293657) (lf 16107044904) (lf 53330676293657) (lf 53330676293657)) (node (lf 927853687049044106) (lf 117661971955796) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3252619) (lf 666609712007053320) (lf 3252619) (lf 3252619)) (lf 963864884028997656))) (node (node (node (lf 4630814725) (lf 864776894657396764) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 12214255668) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 16844898312) (lf 66526963769431) (lf 66526963769431)) (node (lf 3342663) (lf 7010555471708161441828) (lf 3342663) (lf 3342663))) (node (node (lf 11879456909) (lf 954848888949997596) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 8855301946572114755638) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15369789605) (lf 134700912394272) (lf 15369789605) (lf 15369789605)) (lf 3506553)) (node (node (lf 1286173) (lf 963875879145439272) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 9150539929242110165056) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056437) (lf 138000521019440) (lf 2056437) (lf 2056437)) (lf 1117010364661170262)) (node (node (lf 2617548835) (lf 7822239236948668891180) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472097464460) (lf 131955623329876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3260685) (lf 999889283538255880) (lf 3260685) (lf 3260685)) (lf 7113965592))) (node (node (node (lf 221195) (lf 774704904928591900) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 1080969471201902644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101304989) (lf 1103478675124649996) (lf 15101304989) (lf 15101304989)) (node (lf 3490135) (lf 999890383050309670) (lf 3490135) (lf 3490135))) (node (node (lf 29138736029715) (lf 8486511165991677591580) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503578662) (lf 8855446061760190873654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040039) (lf 134701180813348) (lf 2040039) (lf 2040039)) (lf 327687)) (node (node (lf 121506572181645) (lf 963886874261880872) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 9150593972437638709312) (lf 106115691389089) (lf 106115691389089)) (node (lf 2007253) (lf 134705074077790) (lf 2007253) (lf 2007253)) (lf 15435874315)) (node (node (lf 29140078370853) (lf 7896071249239915102252) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174932173) (lf 15033172058) (lf 16174932173) (lf 16174932173)) (node (lf 3293467) (lf 666609715228344332) (lf 3293467) (lf 3293467)) (lf 12482723864))) (node (node (node (lf 112711552966797) (lf 1116978477548339228) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 14227767348) (lf 11879702695) (lf 11879702695)) (node (lf 123160269275294) (lf 1103478675661520916) (lf 123160269275294) (lf 123160269275294)) (lf 3375461)) (node (node (lf 116558702747780) (lf 954857684640038952) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644571321) (lf 105565599039546) (lf 16644571321) (lf 16644571321)) (node (lf 1957999) (lf 1103486373450989606) (lf 1957999) (lf 1957999)) (lf 7113965579)) (node (node (lf 14966595743) (lf 126450683035688) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128261) (lf 117661435084876) (lf 46734412128261) (lf 46734412128261)) (node (lf 25233924214) (lf 138004682096708) (lf 25233924214) (lf 25233924214)) (lf 1026906483658555416)) (node (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 126459138850916) (lf 6107603027) (lf 6107603027)) (node (lf 3195179) (lf 6125012668180596998164) (lf 3195179) (lf 3195179)) (lf 116554273030168)))) (node (node (node (node (lf 1335443) (lf 1117015860944044056) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 11543593004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 134155184283858) (lf 137999849668616) (lf 134155184283858) (lf 134155184283858)) (node (lf 3211583) (lf 101165405241370) (lf 3211583) (lf 3211583))) (node (node (lf 1433759) (lf 7822284264148849655836) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 136347495776308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7181459491) (lf 1130534358689366042) (lf 7181459491) (lf 7181459491)) (lf 3457393)) (node (node (lf 50031738707987) (lf 1035927976698888232) (lf 50031738707987) (lf 50031738707987)) (node (lf 368669) (lf 1080966172667363386) (lf 368669) (lf 368669)) (node (lf 16175194289) (lf 138000118366250) (lf 16175194289) (lf 16175194289)) (lf 1026932871938015243)) (node (node (lf 87046201075363972919787536) (lf 864785690750517292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 3482023) (lf 720657306387382280) (lf 3482023) (lf 3482023)) (lf 1080958476085461016))) (node (node (node (lf 90169886736517) (lf 1026906483658653724) (lf 90169886736517) (lf 90169886736517)) (node (lf 24741897609229) (lf 1035930175722176564) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332377) (lf 16845045768) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293515) (lf 101166076330020) (lf 3293515) (lf 3293515))) (node (node (lf 1450129) (lf 8855392004271011168284) (lf 1450129) (lf 1450129)) (node (lf 12550856883) (lf 8855355989767643299894) (lf 12550856883) (lf 12550856883)) (node (lf 61029808136231) (lf 1130525562998865952) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 1946378261) (lf 1035933474257109032) (lf 1946378261) (lf 1946378261)) (node (lf 105015911309471) (lf 8486466149786613104704) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439)) (lf 9329000538)) (node (node (lf 11476967587) (lf 8855256905078282829868) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 1008923971389489238) (lf 7449731147) (lf 7449731147)) (node (lf 3244303) (lf 909823886718533640) (lf 3244303) (lf 3244303)) (lf 864791188308672536))) (node (node (node (lf 1269899) (lf 819740897712701468) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 1035940071326974004) (lf 1433647) (lf 1433647)) (node (lf 1008927826794610844) (lf 137998105100300) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391835) (lf 130854232637528) (lf 3391835) (lf 3391835))) (node (node (lf 29138736029701) (lf 8486529180390187106332) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639155) (lf 1035927976967716918) (lf 12416639155) (lf 12416639155)) (node (lf 136355549855972) (lf 1130514568150859812) (lf 136355549855972) (lf 136355549855972)) (lf 918828887084204043)) (node (node (lf 990878240020267148) (lf 1035944469373550632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272032) (lf 8855464081656258527296) (lf 106115624272032) (lf 106115624272032)) (node (lf 7986798679) (lf 134702925643838) (lf 7986798679) (lf 7986798679)) (lf 1138794)) (node (node (lf 55528894275589) (lf 8855301941074556616748) (lf 55528894275589) (lf 55528894275589)) (node (lf 1843405) (lf 868442) (lf 1843405) (lf 1843405)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321)) (lf 1026926274868150296))) (node (node (node (lf 7527046286980976582794) (lf 7527091322972686172188) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 14362001460) (lf 12819226795) (lf 12819226795)) (node (lf 53332690018337) (lf 134700107071508) (lf 53332690018337) (lf 53332690018337)) (lf 3506533)) (node (node (lf 12215107730) (lf 1080958476085461032) (lf 12215107730) (lf 12215107730)) (node (lf 34638576050203) (lf 9150539925943575281722) (lf 34638576050203) (lf 34638576050203)) (node (lf 61030076833871) (lf 134701315047462) (lf 61030076833871) (lf 61030076833871)) (lf 12214255627)) (node (node (lf 1564831) (lf 1035951066443415592) (lf 1564831) (lf 1564831)) (node (lf 56630687948871) (lf 123158993305676) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905708437688) (lf 134705073340486) (lf 136905708437688) (lf 136905708437688)) (lf 10469212184)) (node (node (lf 100617059360931) (lf 8855401020266358947884) (lf 100617059360931) (lf 100617059360931)) (node (lf 5839151171) (lf 1080990361923174502) (lf 5839151171) (lf 5839151171)) (node (lf 3178801) (lf 6493992585651732906004) (lf 3178801) (lf 3178801)) (lf 116555346771992))))) (node (node (node (node (node (lf 286731) (lf 1008923970718318616) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 1116987273641672748) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916691) (lf 134699569741832) (lf 14295916691) (lf 14295916691)) (node (lf 3375413) (lf 828753600833699860) (lf 3375413) (lf 3375413))) (node (node (lf 385055) (lf 8486322014807327686684) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 1035951066443415604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101304993) (lf 1130493676758532122) (lf 15101304993) (lf 15101304993)) (lf 3457383)) (node (node (lf 18143619751945) (lf 117653515960360) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126002723126591642) (lf 117660227125306) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131957436235950) (lf 137999850078246) (lf 131957436235950) (lf 131957436235950)) (lf 1035930175722176519)) (node (node (lf 53328528793625) (lf 1117018059967332392) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821735768159698950) (lf 131955086458956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007261) (lf 138002265997386) (lf 2007261) (lf 2007261)) (lf 125351036780568))) (node (node (node (lf 1409359877) (lf 15435874328) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 918834384642424884) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232775721031) (lf 16443179016) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178821) (lf 909828290536620064) (lf 3178821) (lf 3178821))) (node (node (lf 1140957193) (lf 864776897476165660) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 102266795671606) (lf 106114751766673) (lf 106114751766673)) (node (lf 15504007331) (lf 1130496975696117792) (lf 15504007331) (lf 15504007331)) (lf 3506547)) (node (node (lf 102815008792731) (lf 102260621656104) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 112163071557696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 974931) (lf 1130525563669954602) (lf 974931) (lf 974931)) (lf 1026937269984591883)) (node (node (lf 123708011454609) (lf 94565113954348) (lf 123708011454609) (lf 123708011454609)) (node (lf 182524098150412) (lf 125358553464916) (lf 182524098150412) (lf 182524098150412)) (node (lf 3227913) (lf 999880487445102600) (lf 3227913) (lf 3227913)) (lf 112155286732824))) (node (node (node (lf 79790579942186610048679940) (lf 774704901304713244) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 918839882200645684) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375445) (lf 855785095410728998) (lf 3375445) (lf 3375445))) (node (node (lf 12013707411) (lf 8486466129995403804700) (lf 12013707411) (lf 12013707411)) (node (lf 3557187621) (lf 116560447045686) (lf 3557187621) (lf 3557187621)) (node (lf 16577847527) (lf 1130496975964553252) (lf 16577847527) (lf 16577847527)) (lf 85769020735499)) (node (node (lf 121506840682651) (lf 963882476215304232) (lf 121506840682651) (lf 121506840682651)) (node (lf 864796144030826654) (lf 1026926274868363328) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056371) (lf 16443179076) (lf 2056371) (lf 2056371)) (lf 1117015862219309152)) (node (node (lf 15235080355) (lf 8412553061706957799468) (lf 15235080355) (lf 15235080355)) (node (lf 1827023) (lf 1035945569153761366) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 5903624713299868942348) (lf 3195157) (lf 3195157)) (lf 1035927976698888216))) (node (node (node (lf 80999653353768227677749252) (lf 963856087936040988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 116554273030196) (lf 3154468903) (lf 3154468903)) (node (lf 12913153249393756454942) (lf 1130534357749841932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3318163)) (node (node (lf 83418980732527781374738436) (lf 1080949679992946716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292327) (lf 7527136375461634375738) (lf 12819292327) (lf 12819292327)) (node (lf 16175177957) (lf 1130534359360454692) (lf 16175177957) (lf 16175177957)) (lf 11543085067)) (node (node (lf 6375612447) (lf 1008923970718318632) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 136352327729216) (lf 5033730115) (lf 5033730115)) (node (lf 16712130743) (lf 138001460691006) (lf 16712130743) (lf 16712130743)) (lf 819740897712504856)) (node (node (lf 1026915284114751620) (lf 112161729380396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16174915729) (lf 1035951066711900256) (lf 16174915729) (lf 16174915729)) (node (lf 3260711) (lf 6051252709085342334988) (lf 3260711) (lf 3260711)) (lf 12885426200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010363385823256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1026915280154820652) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369429) (lf 134700509380616) (lf 48933972369429) (lf 48933972369429)) (node (lf 3522869) (lf 792714904183635988) (lf 3522869) (lf 3522869))) (node (node (lf 1187979) (lf 7084387479601361141788) (lf 1187979) (lf 1187979)) (node (lf 26941055115281) (lf 1035953265466703924) (lf 26941055115281) (lf 26941055115281)) (node (lf 7181475939) (lf 138001058578458) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 10330573015638421438472) (lf 131948911951912) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 483373) (lf 9150593969139103825978) (lf 483373) (lf 483373)) (node (lf 131407076245678) (lf 1130534359494672422) (lf 131407076245678) (lf 131407076245678)) (lf 12483387450)) (node (node (lf 53330676293661) (lf 131948912394280) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979639883) (lf 8412679184486756958292) (lf 58829979639883) (lf 58829979639883)) (node (lf 3187075) (lf 138003608223832) (lf 3187075) (lf 3187075)) (lf 819749693805658136))) (node (node (node (lf 2483134469) (lf 774704900767809564) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654346) (lf 1035927976698888244) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53332287348821) (lf 16442228744) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227975) (lf 6494019616045590200356) (lf 3227975) (lf 3227975))) (node (node (lf 3288473609) (lf 8486421093999130017820) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 8412580088802280210486) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 195719848542244) (lf 138001058627616) (lf 195719848542244) (lf 195719848542244)) (lf 3424633)) (node (node (lf 837756402579759242) (lf 12482723880) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 11732412989545260630046) (lf 8486457142587358347328) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 679987) (lf 1130507971886301232) (lf 679987) (lf 679987)) (lf 14227767307)) (node (node (lf 1008911880453079184) (lf 6863008545114027376684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121509793849485) (lf 1080980466318524500) (lf 121509793849485) (lf 121509793849485)) (node (lf 3178765) (lf 90164517175304) (lf 3178765) (lf 3178765)) (lf 123151745187864))) (node (node (node (lf 9740061028098951421958) (lf 7822194192156302082076) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130304007577741) (lf 1026926274868150324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1558295504352788506) (lf 1130493675819008012) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490133) (lf 101166210547750) (lf 3490133) (lf 3490133))) (node (node (lf 1728659) (lf 85769021243420) (lf 1728659) (lf 1728659)) (node (lf 1499191) (lf 12214550582) (lf 1499191) (lf 1499191)) (node (lf 16175128805) (lf 138001058660388) (lf 16175128805) (lf 16175128805)) (lf 112155286634507)) (node (node (lf 88521223348365) (lf 1035940071326973992) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592289) (lf 8412724209487914467392) (lf 4362592289) (lf 4362592289)) (node (lf 9224480056518695862450) (lf 138002266783818) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15301640203)) (node (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 136353804124246) (lf 16040845519) (lf 16040845519)) (node (lf 3195163) (lf 6493920523659648335884) (lf 3195163) (lf 3195163)) (lf 954865381221548056))) (node (node (node (lf 95118293049477) (lf 1035913683047710748) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 116555346772020) (lf 7449468967) (lf 7449468967)) (node (lf 123160269340878) (lf 1103473178103300116) (lf 123160269340878) (lf 123160269340878)) (lf 3440993)) (node (node (lf 954848892909928580) (lf 94561490010152) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 8486367067296275890234) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906676909) (lf 1130500274633703462) (lf 15906676909) (lf 15906676909)) (lf 6040223755)) (node (node (lf 10805829787) (lf 1117010363385823272) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128323) (lf 116561923440716) (lf 46734412128323) (lf 46734412128323)) (node (lf 1117028512710705334) (lf 134705073340484) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 963856087935844376)) (node (node (lf 56628540153895) (lf 954857686116761644) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080987069697327248) (lf 15033253984) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3457321) (lf 828753600296828940) (lf 3457321) (lf 3457321)) (lf 1117004865827602456)))) (node (node (node (node (lf 1597573) (lf 1035951066443415576) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 134701180551176) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3522871) (lf 6051252716781923729434) (lf 3522871) (lf 3522871))) (node (node (lf 1302667) (lf 837755299711893532) (lf 1302667) (lf 1302667)) (node (lf 62126769446953) (lf 1080990361923141684) (lf 62126769446953) (lf 62126769446953)) (node (lf 6913024067) (lf 1130514567479771162) (lf 6913024067) (lf 6913024067)) (lf 3342703)) (node (node (lf 50029725442067) (lf 918834384642424872) (lf 50029725442067) (lf 50029725442067)) (node (lf 532509) (lf 1035930175990972474) (lf 532509) (lf 532509)) (node (lf 24696987696) (lf 134701583466538) (lf 24696987696) (lf 24696987696)) (lf 12885426187)) (node (node (lf 87045020344130017658339344) (lf 16643981352) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 113263389532298) (lf 1117009263874228308) (lf 113263389532298) (lf 113263389532298)) (node (lf 3260675) (lf 693631310173929480) (lf 3260675) (lf 3260675)) (lf 1008900880973791256))) (node (node (node (lf 10000375941) (lf 954848888546983964) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 864793387331960884) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348761) (lf 134703730999304) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162443) (lf 7453277329477995986980) (lf 3162443) (lf 3162443))) (node (node (lf 1187981) (lf 8412670146501176623132) (lf 1187981) (lf 1187981)) (node (lf 1080969475564863632) (lf 105565330604086) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15906676901) (lf 137999447277600) (lf 15906676901) (lf 15906676901)) (lf 3539321)) (node (node (lf 18143888236565) (lf 105559156588584) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 116561118134336) (lf 106115691372719) (lf 106115691372719)) (node (lf 2007267) (lf 1130514568956166192) (lf 2007267) (lf 2007267)) (lf 125351037190155)) (node (node (lf 2885984291) (lf 7896026213243641315372) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 3293453) (lf 101166210138120) (lf 3293453) (lf 3293453)) (lf 131948911951896))) (node (node (node (lf 352267) (lf 8855211860285916020764) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 1116998268757737524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 3178841) (lf 101166881636400) (lf 3178841) (lf 3178841))) (node (node (lf 46732801122323) (lf 1008892085552283676) (lf 46732801122323) (lf 46732801122323)) (node (lf 1396180759832092722) (lf 9150593966940080570422) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1974501) (lf 134701180829732) (lf 1974501) (lf 1974501)) (lf 327691)) (node (node (lf 720662262378037388) (lf 116554273030184) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 123158187999296) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495)) (lf 131948912394251)) (node (node (lf 55528357437477) (lf 8265006130714777223212) (lf 55528357437477) (lf 55528357437477)) (node (lf 1843407) (lf 15301640282) (lf 1843407) (lf 1843407)) (node (lf 3326235) (lf 666609715362562060) (lf 3326235) (lf 3326235)) (lf 954868679756480536))) (node (node (node (lf 6346382602072256233604) (lf 10469408796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1008923970718318644) (lf 12819243183) (lf 12819243183)) (node (lf 1008928926440472734) (lf 134702523645972) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391845)) (node (node (lf 12282224787) (lf 963864884028997672) (lf 12282224787) (lf 12282224787)) (node (lf 1531963) (lf 918836585679126586) (lf 1531963) (lf 1531963)) (node (lf 62129856929895) (lf 1130507971215212582) (lf 62129856929895) (lf 62129856929895)) (lf 425995)) (node (node (lf 1302683) (lf 7114276904) (lf 1302683) (lf 1302683)) (node (lf 11953868503918561476612) (lf 1035940071327088716) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 206716307161176) (lf 138002265882694) (lf 206716307161176) (lf 206716307161176)) (lf 1035913683047514136)) (node (node (lf 88859811120682653817520134) (lf 8265105209906579554348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933443) (lf 15301689444) (lf 5704933443) (lf 5704933443)) (node (lf 3244331) (lf 6051252713483388846100) (lf 3244331) (lf 3244331)) (lf 1008922871206674456)))) (node (node (node (node (lf 1597587) (lf 15033171992) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 131952938975276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134154714497172) (lf 134701583253512) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244351) (lf 828752502127362080) (lf 3244351) (lf 3244351))) (node (node (lf 1695903) (lf 7896071240443822080028) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 868404) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15504023779) (lf 1103472079396962336) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 12214255656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11658630516849915559964) (lf 12483117114) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1974509) (lf 1103492970789290026) (lf 1974509) (lf 1974509)) (lf 112157300195335)) (node (node (lf 106113677910173) (lf 954857684640104492) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336231399437) (lf 8855446078252865290324) (lf 42336231399437) (lf 42336231399437)) (node (lf 3514795) (lf 738671705165299720) (lf 3514795) (lf 3514795)) (lf 1116987273641295896))) (node (node (node (lf 73735) (lf 1035913683047612444) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 102261695397940) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 134705073340424) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391821) (lf 999889283538681892) (lf 3391821) (lf 3391821))) (node (node (lf 1204243) (lf 9150539909450900865052) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 112162400469046) (lf 12282388643) (lf 12282388643)) (node (lf 13208400242012121219142) (lf 1130534359092019232) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3383707)) (node (node (lf 18143888187405) (lf 105560230330408) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084410014100092207262) (lf 963875880487796800) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2023651) (lf 1103512762401538096) (lf 2023651) (lf 2023651)) (lf 737287)) (node (node (lf 12013838499) (lf 100067101294636) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 9150593984532266614870) (lf 6375989319) (lf 6375989319)) (node (lf 3260687) (lf 96762929217544) (lf 3260687) (lf 3260687)) (lf 918834384642424856))) (node (node (node (lf 1400971) (lf 837755296490618908) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1080976068271767604) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 1103492968776024076) (lf 1826911) (lf 1826911)) (node (lf 3440987) (lf 1071978769453793374) (lf 3440987) (lf 3440987))) (node (node (lf 46732801155093) (lf 125354795368476) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (node (lf 61030076604459) (lf 134701180977188) (lf 61030076604459) (lf 61030076604459)) (lf 1026915279751708683)) (node (node (lf 990879889489035404) (lf 116555346772008) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624206496) (lf 125357211287616) (lf 106115624206496) (lf 106115624206496)) (node (lf 7986798647) (lf 134702925660222) (lf 7986798647) (lf 7986798647)) (lf 16643981323)) (node (node (lf 125905692565667) (lf 9150449846254446313516) (lf 125905692565667) (lf 125905692565667)) (node (lf 1974477) (lf 16107044954) (lf 1974477) (lf 1974477)) (node (lf 3277089) (lf 8781316788803793485836) (lf 3277089) (lf 3277089)) (lf 1035933474257109016))) (node (node (node (lf 7527046286980775231620) (lf 7822239228152575868956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 126450683035700) (lf 16040452267) (lf 16040452267)) (node (lf 193520556818520) (lf 1130514567077117972) (lf 193520556818520) (lf 193520556818520)) (lf 3539301)) (node (node (lf 14362591378) (lf 1116987273641295912) (lf 14362591378) (lf 14362591378)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 61030076833839) (lf 137999849930790) (lf 61030076833839) (lf 61030076833839)) (lf 954865381221548043)) (node (node (lf 1826975) (lf 123152416636968) (lf 1826975) (lf 1826975)) (node (lf 12027664488512300269574) (lf 125358016593996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056379) (lf 138003608223814) (lf 2056379) (lf 2056379)) (lf 94560953106456)) (node (node (lf 127005875298467) (lf 9150548925446248644652) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 136354877866086) (lf 5839151123) (lf 5839151123)) (node (lf 3211569) (lf 7010501419716539875348) (lf 3211569) (lf 3211569)) (lf 1080980466318344216))))))
set_option maxRecDepth 524288 in
private def p26517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137c36288cf011a111c2dc8d0b0b1e11d42ec847b03353c7e2bf805100aa015c6448ceb02f23c7a7b0c3c119fd3d7e0578c1c9ebb02bc0558ee518113d6e0308397075a31727acc0b1015e30527abc237189d3d5601380469ea7340c25e8d769ea31aec2d84ed19da20a727a7cee518a13d361678ed69e97322425e8c949e9312bc774c5311dd219d27a3c0b71e8b00e403b4f438d7617d2788cf110bc93d060d283609e7f01047924f3d82c604e404680691e7716e435c85ae9e7315fc58d4ee5878a3b92787c3bd078235da2ccc5e10bd2163c2cc85a30c663c3a2cac5951e6f16f40464f35811a16e42de858f0b2a168c3178f0f9e1e012a799c08d070216f4798c6a90c5d3cbe123822e9e5b17a433386329e5701040218cfe9e5306cc1194f27997a3b746ab4f25837207d2791c4bd06d20e1a772c05b1dc93c8625e83809e3f3aec13e801d04653bae7758caa9e3b0f0469a4f1b89be0da422383929d8b3b142bf8f1b06c20b9c1a04f1b850215fc0b98342931f263c10c892c853f0a7c04645ff80ce0a6c2d886bb0bfd3c660308f17878a028a762c2810afe0b7c7624f118d5216f214fc5c1053e18162cc86049e1f00141c04f0b80aa015c6454f07808e3b3e0468ecf0b453bd614082df04053b6634985d29d8f15fc10c892e822b16042bf8ec71e16016c08a8ed905023c3c12a81c304653b9e2bf835305be0d0276cc11519ce343c76c820f18893b6608a8ce71a1e06d40208ec7046a16042bf8ee70102021c0b08ed9197e3bec6a0825504fa0d241a28eed859e0d2c78a4ee7822a339c68781b500823c2c02d8f071d8e15fc7768d4104ee090c695805704ce3bd47738349059e07cc2f286a90b7a028c1db808c9dcf3b1c78582431a56099c02b80410afe06046c98ecb011a16f42ca85e51dae0b3c7734ef59dda350477d8cbf015a3112773cee706813bb608a8ce71a1e06d4785805b1d8e08d42c0857f0512095413e8233003a3bbc64e80551dda3adc0588cbf1dea356a776c27d1e16016c78383b71d96028c0c08d929d6f0984020857f011a3b4c2de834b0b2a0d042f282cf03e504560be857f022a320e140834385ce0d2208acf0b1d8e092c6a08c45015e091c6958d0f0372010475b8c83026a3bdc64e80391e0e016c03c825f00ae08d42bf834306820d2c14d85fd0b1e0eb42c685f31aea362c10e802b06ce04540074ec99dda178275bcf0b1d8e092c6a08eb71d92343a75bc28103763adc1014c838686320a775c1451ded320e6418cbf0afe3bac1a04c83988a3c2c7638f110502343c1258d410afe0d0c1a0834b19053c5614d8e9303e53c4e35c85e09e23060c7858ec7049615fc1a28ef306c13c3e13b857f02fa3b9c1a24f0d8d76173a785cec71e1209dc2bf8f0b02fa0d12785cec71dce3c262c0857f04ae096c02f827d1e053c1e76385810afe023c0488093068a0a9c05b82571e0b096c781c1bd04653c0635c862a9dff173c77ec6bb0b753bee0b9857f04ee0d5c1a24ec79d8e356a77cc0b1032e023476785d89def15fc097c05d025d3b36766813900b6319a77ac57f02e60d541a24ec79d8e3bce0be857f05c20d22777c1791d753b1e76381eb1a5615fc0498099013a0a0413b8d0f1a8208dc11d8ce718ce00e403b813505c20d041a58355197e3114641ceef020e320c778c0c301f93bbe10880b11db201040cb85dd0b2a169c0274eed8d72168a2e3c6bb0b8d3bae1aa8d5a9dd31afc3504ee786a6356a0f5c57f00be07aa772c3ad072d3a360308e8c9dc716642f4468b8d7a1a2a770c2e101f93b7e2f4808d0b3217020f5c27d045d07960f2801503d53b762bf82e106aa0d0276dc57f1da93b660b0857f02c6327476ac05d1da93b5e0dc81f29dab032c0994ed385363b4604685fd1d9f1ae42dc4ecd826a04dc09c8c8318ce00dc03b4ecb877e360a763cec7050209dc6878d4112023b261088c449d8f0d0c2bf8ec582fa0d22761c09101260d22760c1bb04051a760dd82048b3b167434e4ebf802e00840f14ebd8b06151429a841c9d7715fc75cc05d02653ade16f8d5a86870b846ad4341868602741a046178aaa115c20e45a18b42185a75ac5550af9071e0e281c70a9d01b622d806c9d67105c32785770b3f167c35a4eb18d5a182635e86089d5f159c2a882eb0af906fe0df80229d5b06f401c81e68c231afc3084eab8626268a754c3f5082d1a9635285308c971ac432545cb8b3e172a753c6470cb71afc32d46518d7e1942752c57f06060c14161822c8953007400f84a880db068c036815a9d47158421b84289d43150c29b8e789d3f09f41154e9d84f608b274dc377001e189c35c858c9d3315cc23f866f8d5e1ac43374e9787e61052063c0c701d93a5606180ec9d27178435c85fc860f15fc183461b8d72186a748c095013e06aa747c09b004506fe0df81c10a9d3a361e5839a9d170f3c0514e89878e06c60ba847081df030c07741ad836202440d64e8789e2162a742c57f163d3a0e05c83590569143613c850c9d03121c2c544739872111c620446f88e6027c2374e7f82ea121473ec3c708e939ee27885450a7239e622d858a9cef15d42578e758d5a19de35e86769ce7114c2c54e71871a113a737c3d707d6028a736c559087215da735c0d1025939a620284070045082e0e1827b0415399e23083fb0891) (q (ReplayFast.packedGroup 6 0x332c6538d211ffb0d442238b4c9fef0f0c0b0803f00aa02342de86a90bca05f40b8835f1dbe07cc25e82cf1ac23ff47fb8cb9088e3fca7fecff706a23ff47f94ff780aa0f0c5a68ff71ffb111c69b4fe982fa05c41af83c31db6058404e80970afe32246488c85191a322c108835104661c5c0d98ff6869f05f40b88ca106be0f0c76d816100ae0d3c6448c91190a32340dc821106a23fda650c3c320023b6c0b0809f012e00fc6508e8519123fa47858f69011a0e6c2de8f4b1ffa32527f4cedb02c2027401f8fc31f6a312c6438053004a083c794c08d1dbb16e435c85a3009532861e1900102e2058404e8097007e15fc02a808d0b7a16fc35486930c5e1794332834f19f63b746528cb9194e32842238233041e11ac00e8f29084a0b3c0804edd878640040b0803f00aa02342de86a90c5e0d3c67d85bf0d2619942dc86b90b4616bc0b88edb013a025c2bf8edd200a401c2238d21045e3f0c11a8fe918c1401e800817102c2119c68e8edb013a160c7e18fb502b6234c0c581391fde313a802c5831a0633ac2238fc302b6314409c88d29dbb0f0c8008161007e015404685bd0d5218bc1a78cfb02fa150c29e857f099a3b7467b8d032007111c7ffc2f916193b761e18161007e015404685bd0d5217942dc86b90b5e027404b857f097a3b74119822f1f863ed40d9823503ea083c7f48c4e9dbb34842238bda99f7027c04e8097007e15fc1cd802106c608cc6758f211a390d3e1e1900102c200fc02a808d0b7e1a4c31085bd0d5218bc2dc86b90b5e05c40be809f012e0d3c1cb839b073a0d8c7728fff19f6400c62e81391db933ee02a8cfb18a200ac09c8068a00700fc7904fff807e32947908cb6869f05842bf8b0b069e3ffc6b1434f85fa0d3c1954b0b8afe2c2c658500182e205f40bf8edb013a15fc05680af014e32146588cbd197e32ac6268fc31dca329c585ccb905fa137c2238b0a9dbf3b7c0fa4fff888e137c17d8b0a9ffb0d8c3548f929ff70bf41954ff98052012a7fbc26f007e02bc04685b90b7a1ae435485fd0bca0a840fa84f716c51a8e35e86a30a613fd629182b49fe715fc567832316193fc601f804e9fdf00fc1078029008d3fb617e83269ef7027404b857f036606e47bd4fe9804a3fa27f5c4bb0a1d3fa609c80669fcf34ac7da8ce69fcb00fc0244fe384d2097c6974fe184e234aa7efc35105413f767db8cc71fb702747604fd9897608127ebc34b05693f5604f809d1fa713242874f29813a025c2bf8ed703e63ca46534fd187863b2a788cf1103f132866538fb519413f3e29182b29dfb003c0468efd0b2117ee33385fa9e0704346a9451b8a36141a665c57f1996344402f8f0286830b841a04fb5837a3ed27e6c39b19b93f2e317837e9f9309cc6754fc78a363a0a7e2c0c31dc118d631186349f87016c2bf8243045d3f0613c8f869f7f053c74a4f3b9e7602327dec039048e06f40f14fbb8b76023277fc2fd011a3bfc08f4fb99a220bf46974fb780be1ff262cc13502723d1462c4fb58afe017c12082309f671e240cb4fb183763bd27d7c0c302fa03f27d6c03f014e019c0248fab8d8a16ca7d4c2fd04393e9e1868b069f4b0fec230844a9f4711845f24fa184ee0d127cfc3f508292c7602b821c8bdf08542f786b295372a6c1868b1c9f3b3aec062815e9f3701742c1857f002600ec01c8131026605bc0af4f99861a2c7a7cbc27304653e562bf830d06262bc23fec57f0ff93e4e31783808b6f17ec33385b69f230c3444b4f4580b602d41258f449f1f3bec64647fd838609ec11947b58ffa1ed453780db10e11ff63fe80d901be22ea3fec7fd01c21de22f7c69f0bdd3e3634985be9f170da41bf4f8984f20f247c3c51d0a153e161fa843f1d65167e2cf864e9f0709d4760466f8cde1202742cf811d090d062bf83530681066e0cd8cee8cbb1af432e4f81861a2a7a357c6b10d5d3dfe2e0808c9efb3b6c6484c8f9df63c22495cedb191d192635e8648921b24ac186890c9ef708cc68a4f778afe3ddc5784f7986a6323a7bbcae106462d8a7bac1a506bd3dce7ad8d629ee305e41a44f6f8056012a76dc1771db53db61428f6b87923d8a7b4cc8b09be325a239c47318213d9e1e480a29ecb0efc67f484b861a212a7b1c50f09a6142a770c17d1dc13b1e1448ec69ebf087c0468efd0be917ce35c85f29eaf15fc4e88f55861a26b2763c1150b1e066a4bbc9771eae314a75bc1b91d6e3b1c4c94f1f80be09f42bf822f046608d40d98eb69dbb0e5c7ad839d004a01a263fc1b9097a07ea639c6a90bc931c605780ab181131a61068211183125de11f823b198d163e2bf817d05c23b741a0834906960264050827d1eb23b6c78585830b1e322c65380fd018631cc0ac8c21026e084408387608f131774362c6a90b4d163e76d858f190a3b6c07e801f01860e6c6348c11192e084408384df0f11163e76d85830afe03f400f80c307360564638858f0b4617647aa86c5181a25dc63f46c59e3e1b127aac57f182a32e44bbc21109be24ac4bb811910813c7e083810918791b163628c15026e065a638c04104ca16e42f0808d078230d41088f2509fa264a362c04104223d520cdc11504ca3b142bf8f5f1e3e05f41708edd06820d241a58099014209f467580fd1db6322465281631ec2160c00f80c3073631c40ac8d03026e) (ReplayFast.packedGroup 6 0x46c02a829f007e0efc79a80bb07923b9c6908b0b00c20e5c053802501460e74034825d1e753cd61df844700aa00fc1e48ee71a42329c5858061072e02b4012839d1e7a0974131834f0a153b9e1e4827f1ec53b7666e8327811a083c0148edc853f027404f8edb053e02bc0538327191a312c7728f871e690c9e0b883269d9b3b946324c539ad2316c2238fe89617349c62984471dca34821a7c51d1a210c9e14f80af015a0d3c65583271dce32ba193c29f015a029c6268ee5069e3edc6538327197e2c2c0bf8cbc864f0a7c056809f013a3b34285429f9db60c9c14f8c949ee7358478dc57f19a70bf458645c38b86023214fc171053d088617e84df063a088214fc17f053d169e6ad85a6853f0d3c14f83271e363edc68e8edb1e16058401f817d1ac20bf4134808d19a616ec35d85cf0bea047c004821d046a3b6c1a78fb71e16058401f808d0b7e1a4c310829f012202747b9832a9e37027c04e8f871fa235fa669c34f1f6e0c9c68e817d1ac209a476d8f0b02c200fc04685bf0d2618846b0826905fa0cac65b857f03121f52193cedb069e3edc7858161007e40046698327193a322c7bb826b0119169e68a826b1ad50c9e1938cd320023b6c1a78fb71e16058401f817d0b4e34546b5826b011a16ec35d86391f9a3c6c6b14fcd9db60d3c7db8f0b19a6058401f8327200235ac68a826b011a027c04e80971a453dde6699001069e027c04e80971e6a348e691839a9a8b0e741cb4327869e3edc800857f1a8a3cd41938d2102fe400c6934327a002351479a8edb069e3edc7858cd302c200fc6ad808d0b761aec2fa82fd064e087411a8f76864f40046a28f3505fa3b6c1a78fb71e16334c0b0803f1ab602342df86930c420a7c048809d03663edc6ad8203059e148c7eb83269eef0a7c048809d1f9d3dce1a582ae9e6b0d3c7db8edb1e1f3a147b48c9c8727137c1c94ed1888e234a6adc2691fc1351666990011db60d3c7db8f0b02c2027c04e8097007e0e6c6ad8d2b04e235126adccd31db60d3c7db8f0b02c2027401f82691a8b0234691c5bd0d5218bc1b18021007e3f641c04cd3a0020f041df817f1b25263e7738d56853f0a7c4c7817d1a5d263e1a7829f131e3c747ea8d40998f137c111822100120c7408f498f9db60d3c7db8f0b053e34441348161007e02342df86930c423b6c14f8c8d069e058404f809d012e263c0bf8d3c931f3edc688826905fa15fc586832f088e0b3c69b839b0042080a267c03f1e690a7e14f834f1d8a133c4c7834f1f6e3b1414f8edb0afe05c46428ca706be324617e8af4931f0d3c14f8ec5069a133e0b88cb0853f0d3c7db809f013a025c2c08183053e142c762835f131e32442678351052e35ac68a8d45198e00840dd839b04aa358c26f88fa998f0d3c04e82e30405133e14f834f013e02742858ec503060d7c4c78c911f6e3fe476d85810afe133c6638c9d1a563b2c12a81bb069e027410182e31ab5331e76d834f1f6e3c2c0b0809f013a025c01f8cc71da6084c66982031fba3ddc01081bb09be3f32669cedb069e3edc7858161007e331c04685bf0d261884167832c899f3b6c1a78fb71e16058401f8d6b198e133c7694cc789f22d8a648c2910526250a4c7c183069e0a7c762835f19222d947db857f06a20a344c78d1499230d3c7db809f013a0a7c2858ec51ff2060c1af8edb0b0616045b28351198e3244031813902b6095c42b4cc7813e0d446b58cc7077a0f047b94cc786a23b6c1a78fb71e16058401f8ed1099f084c669429f83063b6c1a78fb71e16058401f85810a22331c8008ec506be3fe4267823504ae3b94300829f06a2169a300cf0f1b060ee46c544cf869e3edc267810d0b4e348c30082371fb5169e0bf8d68899f14441a78fb70b4e133a300c35113c1169e01f80290426011c2d386a90c020a747ef82371a29133e1a7817f013a133c6714ffb8b7202327edc34f02fe338c7ed8d569fd33b946b14ecb86a20bf44e04cc7869e331c1e18fd51d95331e2888edb069e3edc7858161013a00fc7628ff9011a16fc34986211fd2084c6698351053e08d42678c871ff6331a267c1bb040a133c0f24cd39ffa334a7f4c08d0b721ae42fe8fb71fd23f7c0dd820305c63512800cfd5069d3ff66a28fdb85c63f6a7fccfe304c634527f4c08d1da216e435c85fd1fbe345411b8cd29ef73c2c64581b91dbd3b36057851d19550d3e04f809d1ec605f41a78cfb99f609bc1388cf699f7343c1368d6a869f40040b8817d02fe3b6c0b0809d012e00fc2bf834f1a1e327465f8d6b1b263b2c02a808d0b721ae42d18cfb1a5608cc0de8ce7041e3fe267dcedb193a01540b0803f1d9602342dd86bb0bea173c04f8091012e0bf40dc821d046a3b3408f81230002111c6c58397073a3cf4650cee518cd0d3e800817d02fe3b6c1a78d0b1ad2326c6508d2705fa33ec1e08d7e99f7328469381b91db6326c02a8161013e025c01f808d0b7616f435d86a90bea18bc11184df1b120e6c6bf83631e41328676d8c9b00aa058404f809d012e00fc2bf8233004206f41cd8ce31b12083c01483bd1e510d3e800817102fa058401f83c319420d7c1a78fe900aa02342de86a90c5e33ec7bd8ca519ee340c7fe8cee9fef0d445a64f7b813a3dec7fb8211041e332a7bdc17d02e20d7c04e80970afe06cc0da8f7b0466))) (q (q (ReplayFast.packedGroup 6 0xa4c69a4d6b859e12ec1034d5b80c20a7c1e283971a8b0f840514ca19fa209a401f808d0b721ae42d78d4100c2328468cc23b078a25de6a28d4e8b2b025415a4287875a0d3408e8d19050e16540538c5304ee35d22cac11d069a0eb468c828716160184050839b06c609747e8816b00aa00fc04685bd0d5218bc4bb82771ad6165425e819a92ef0474585803f1ac23c8467b42878142097429e8543099a085c7e8816b00aa00fc2bf832105fa0a1c4bb808d014e3d6c6508b1b097a3d3a4bbc25d0a7a150c266816b0afe25dc58d8b1f09ee148c59049778b7e1a4c310853d0a8613344bb8d0e9a330d3414f8d191a2635d268cc3ad023a346429e8543099a3f440b580551ab635ac585857f1d6e12f417d8b1a9d6f33dc0cdc19b19e535ae6b08cff1d6e34d26adc34d053e344e0308d129a33047429e834d0a8613341d6816b00aa0a7c2bf82fd1a322c6c58f84f716420f147e64d199a32029c6504d199a1e09a429e8543099a3f4401f808d0b7e1a4c31089769a270f14630c0bd014525de2bf8b1b065e07bc49743ad853e15fc1d689771f6e320c68a4977823a0eb45858fd102d601544bb8c6104ba09f41398d6119ee34bc25e80af0422133a630c977069a01842bf8edc961704546b54977875a34544bb811d1a5633ac13783ad1a2a09dc7ec49779de6344a1d6c34d00c204747e8816b00aa00fc2c083ad014209741cb839b073a008400b836318c23edc13a8d191a2200ac0578b0b011a018c2dc82570d7216bc313806b06f225dc25581e698c30d341d680a104ba31841398d5b1aeb3b9462b4d5b823a0d34030839b003e3f440b58055053e00fc04685bf0d26188417c861f065d348e01f8d0f1a8235d41088f6e98c304746308d2a875b0d34030811d1fa205ac02a803f1faa0eb47db8d1d1ab602341e28d229fab018414f80a51e2d0eb608e832119f60d340308fd102d6015401f857f011a16e435c85af075a318476ec23300420f141cd4d4f804a01aa630c11d0a7a150c266857f1a3a33ac25e82f916350eb603080550afe34ac1178233046a00840de839919ce0e741d6802900d6319a1a6c447023a3f440b5805518c2353c690834d1ac60a0413b8fd51ff90d362238d4f1a42318412e811d1fa205ac02a803f05fa3b7413a8d37015e02342df86930c420d341954edd823a111c6a78d2105fa3b72765c4250205353e630825d012604742238fd102d6015414f803f04fa09cc6b18d37015e02342dd85bf0d761a4c2e786211a9e0cbc19582cf06960d4465c81a901fa04d405f811e9a9f3184223827d05f2358a630c11d088e362c7e8816b00aa0a7c01f857f18c234841358d4f1d96358c1a48fd5011a16ec2de85bf0d761aa434985f50bca18841738fdc9fab02b40578fd519713b2e690857f05fa1c3c05180bd1d95353e08e84471b163184690826b1fa205ac02a803f012a3f7c04680ad015e32e469b8523056a0d646a74fdf823a111c6c58c611a4209ac14f857f0b7a1aa42f28fe91fbe358a7f4c5bf0d2618846c5826b02d614f42a282fd065e0b3c21681029dbb362c2a1853d0afe3fa2630c11d088e362c7e8816b00aa3b7405780a71a6e3f0c6304ffd9a0634dc75bc2111d6d3fa62668f5316353f861a18d629fbb09ac14f857f1a063f846b18349068a0b3c7ee4fe19a0606e4135816b00aa0bf410e831506553b7601f857f00be1ff41198d03037a09bc76e4fdf86920d141678fdd1a060b7c6a74fdd807e3b5c1088d4f06a634da6b8c1f30c3f0b3c07e411d80aa0a7c01f811d0c3e3f747bb8d271ae200ac7728c65014e3f7c12e8279050634f4685823b0372084410e804b0d8a17da7efc3cd1f9a142a7eec61f00aa00fc6c48f6b04ba09e4141828504fe34f46858d691a4e02bc0dc821102d235fc1e483b91fb73e4c76f4e9384220a847498ed69faf00fc1c04f3586a6355a193c03f0afe1ff41198d0b037a09b41938ce28c3f01540b584471e6a0264050825d04f20a1430f8d611ac634bc1cd80af06c616547c9c4bb0a32141230fcf3504fe0a0c13c825d01420264223816b023a01547eb83971dca0e6c1b18fd918ae0f7c01f85050976165467f8d350422187a2cac03f077e16547c94c57815e029c62b4f93807e3e4a7ecc16b00aa00fc5858d111a3a33ac0538025077e08447944fd784fe0a0c13c825d014200fc6908d371a06084428c861f837215fc28284bb03ea17943548b210bee187c10e829306553cd67b18f35088e0f347eb4fd59df634da79ac447023a0a7c2c0857f0792142c28e8f351f9a348469b8ecb0146016c630825704761b6a765cd371a420c842c0857f017602dc65c835f18c2095c11d8eca9f9b01847ec83969e6b16042bf805f045e08cc05181bd1f9916ce05f800b0b630dfc21280fe84373cec033411d823a086c6b482851de6355a10dc29f0b0215fc17e8d2700be09fc1178233037a0f247ea411d9e6a04747b68d60823b3cd4223811d0232046c02a803f077e3f6c1e48f6d18a6358c053802500c20e5c1cd839d06c601a42d985b10d521aec2c985bb001e086c0464fd79ac60a147eb4fdb853e0f247738d211a2a01841cb82850a163f661f380a29faf3bcc6a74f35888e0bf479a8d1d1eee35da7eac50b014614747e6c0b704b53dde2bf805f04fe08cc01083cd07353cd617e84470232) (ReplayFast.packedGroup 6 0x44c65082751cfe225c5858601194e09ac6b5808d1aae3f826b5c57f02c60d0c6584d5786d2109401f85bd0d523f2a653cfb70afe0d0c68a489784ea3e1a089ccdd0016047402a829f007e3f0458583c11aae0cbc31786a90b7a02340b181131cfe32e4658834d84ee344a089c00b19ba3f0458583c100aa0a7c6ab803f023a0cbc31786a90b7a0234089811b02c618ac35c85af0222160c2bf8389194e0d34031802500d20e3444b8e7f02b50cbe1e0829f08f2109401f832f06c60da46ad8f530709356e030839a9aaf0974135826f19d6017c630432f87820cba6a7c2111319045e2bf811698a709941378cee8017047400580ad18a6047400580ad014e313402d80af071e0d3417e80a5053e337468c8ee5194d346613a80a2989b39fc6264ca78a8614f42bf8fc1099a39fc65c8cbf194a137c2e0438f9cfe32aa1a6ce7f194e0e2c626411789be2c7a005c00b00c20d3408e400b823a002c6638d77023a045c0058cc705fa0ef41c783b71a323f046c14d19864215fc69a8e7f196e0d7c673c35115e1331e14f83b708ea11ec0b4803f0772180473f8f6b1972361c13c8283021a34dc681821106a2013c3c4819c8017045c134816900aa00fc04685bb0d76173c2fa800b19ce331c6bb4ce7801604746738d83162e047414f8ce708ea045c134805502d233fc0dc8d831a32353c1f485049a9f00fc25d8edf042234d268cc27919ce3e1c6c14ce7879e360a005c11704d201540b4803f011a16f4354862f0b761aec17e811d053e337423c842506fe17d42e780550016003408f8ce3863a087266ec3c70239331e17e826902d201546634c67879e2c5e1418fd2822f047408b861f80c20d361e5829f08ea08861ee8396822f04741108601069a09c40b4811d00aa00fc04685bd0d5218bc08b8fb71a4234741b483c7065f0a7c01f8b16822f0d341388169023a187c08b832f023a05a402a8cff04e200fc046805f0b7a1aa42f285b90d7217f4138829f007e15fc69a821118ce08d4118801d036635c2633c27105360d44629ce7f196d0cbe138805502d200fc04685bd0d521794317829f065e340c7a98d37042207d40fc800d059e3b2c1c3432f80aa00fc04685bd0d5218bc14f8369065e33bc1a780a1162f11e4212837e869f017c2dc86b90b4600fc2bf8233037a330c014821300950cbe1b4803f011a16f4354862f053e0d3a08bc05f00aa00fc046857f04e63ed41c5822f046608d40d981171aee16ec35d85910b721ae42d78055007e336462e8029065d045e02a803f011a16ec35d85910b721ae42d78b170052313c6818c5106d2045a627c03f097a083c76f4b178b761aec2c885b90d7216bc02a803f19ba313c1b48025022f045c033461f84e201540b4803f011a16f4354862f1a4233ac68e829f007e0da41a7c4bd070e10941e38478869b04741108d8b0c0234ac02f87fd1a1e0c8467d816900aa00fc04685b90b7a1ae435485a30c5e0be46a082111b060da402f829f007e15fc1bf804b084a0094014847918ce339c0508f2e85f316f435485e51a56017c3fe8d0f064233ec14f803f0afe3f9c139820f036a08cc0f9801d0c3d08860b48055007e0f3c1108fb70506142c68e898f05f218bc35485bd011a098c1a7422184420eb41a6898f850e3b9c68e428787720a1a1d6c26304da33ba1a6c221079e05a402a803f011a16f4354862f0bca0be468e834d04fe3faa1a6c03f0afe33fc68e8d3500be09fc1198211036607d217cc29f079e11e4212803f1f160a1e7738d2084430f3c7e0411d823a0a1c1108d7f05f2314c58b8d69069a058c793434d9b260eb413583c100aa00fc0dc834d097a263c76f4b1798a601540b48b1698a7029c7664b179b2609ac6bf83c100c200fc04685b90d7216bc58b8d3d1dca0f144bb8c64962f364c6bf83c104d600fc04685bd0d5218bc2f28d5b1b2609ac6bf83c1053e00fc68581b9097a07ec1c28327859e3b2a17cc11d050e364c1108d7f0782018402a8d270ffa342c13784bd162e0be46b48169064d2c5e1438d27044202bc7ea82731a790c9e03087fd1a1635fc19384cf131f084469e432780c209cc1934221823a0a1c6c98d89044202b405780a7197a34f46328efb1ad20e2c69384df05fa263c13a85231d06355a4c7cd0b1b26150c29e857f1afe13342e0c4bd162d0e2e1398fc2844304741438d931b120ef41108d6905f2349c26f838b075b342c4c78ec487170a1c1a68d3d0422264a1a6c29f0afe09dc79a834485f3015414f803f0afe017c3fe827d03d6342c1198349068a08d413781b3037a0b3c1a58ce3041e07cc2f485e10cce1ae42e085fd011a0a6c0b18d3d1df632f2110c11d050e364c1de8055007e05a4138808d0b761aec2e785f505f23edc69384df05fa08841118009023d0be61438d0b023a364c6bf85430a7a12f426682f91e710cbe6a780670716045e08b800e850f047414f834d075a0a1c1978d19014e314c1408d131d8934661d6811d069a0a1c1978b0b04d601847e8816b00aa00fc04685b90d7216bc6b58ec51a5e34646294977847625da6b5c34d050e356e14f8ca184ea344a197c16b00aa0bf46ad82751aea01846ad80a107360d8c010827504d2085c7e8803f0b0215fc0468ca10b7a16fc2e086a90d26199c31786210d2a0cbc1958ee504ae27446b585011fae)) (q (ReplayFast.packedGroup 6 0xaae091811307720efc69b861f1a7908660918113000a08647e8828705560f042d342ab961634ac6c9805f0ffa39fc687835f197e08441a88936850f3c746a042198246066c68e83bf050e187c693419b9eee263a091c113000a086409182ab1d8a066c4bc4343807e08441a1458f850a0d241678345069600fc1088ed70bc21ae42fe82a10a220f2428542ab9eda048e002858f1ee6163c38185b300aa00fc10c811302463edc7fc808d0b761aec31c85b90d7216bc00282ab16160e4c6b180611dca0f144bb8c5a85570aac2c7c1231f6e163c68a470382460d3e14183c91fa5048e0918cff04320014197c21112f1048e2d98055007e048c67d808d0b7a1aa42f28219065e0d3c17e8cf71616084425e8f24869f001439c432f800a048c2d98055007e33ec04685bf0d2619942de86a90c5e08643818d0f19d60d3c1978cdc869f02841a74703824616cc67d853d0a861334002800b0226015401f808d0b721ae42d18d228247048c2d9c16902c6225c1c741238b66044c7f18219000a015401f857f011a16ec35d85cf0bea25d467b82fd0e0604940918009026a087411a823b046e31447a38cc292eb16f435485e5079200fc108873d9f263c922d9c21907923b9c6538d1502d21cf210cc113000a16cc62c8d351d8a33bc6a085430a7a16042bf84bd099a2f645848975041e318410b84df043234dc5018ee504ad3186688827d199531667b685b3822634d40898d2f02d231840028c591f6e16ca630c1131a6a044c69781691dce16ce2d98d10833708440cd4c5d859e040a62cc53d0a861334677800b1a8116ce02a803f02263f8c04685bd0d5218bc2dd86bb0b9e085c002829f1f7216ca39ec055007e02342de86a90bca16ec35d85cf0b721ae42fe85a3000a33ac68a8211189a012c25d80010006141409281f30a220c8c15043438142026c2bf8233045e06cc11a8f148227001414f811304ea0d0c1db873c8b4f0be46bf4343822609d414f834302d235ac77d8e7f071d0d0e0898275053e15fc1a185a702263edc0028c588e7b02f439e4c599ee634722d3c11304ea0a7c2bf8343022609d47db800500aa0a7c01f8c591f82169a62cc11304ea3edc0028055053e00fc1e485a78b4e02342dd86bb0c72163c68a8b0b1a260e4c6b1473d8e86028a1c9c36907251ce62bf8b0c871f05a40b58d688557001478d4113853e044c15583b71f8209dc68986008557044c13b829f000a0aac1c780bd1a263f040518d03022a017c39e84df19d50e3e089857f04ee0a7c1a283531a960aac0898277053e00142a1853d1f82045426684bd0e723182155c1131df60e3c1e382aa871f044c2bf8277053e0d141a98d4b0792044c08a857f04ee0a7c1a2835319e60a7c08982770afe0d24167834506a60d2c77d8055007e09bc25e808d071e16e410786b9195e333c2ec8f0318b2065a1c7cf1101190aae0b58163197904761338ed68227001408e82ab076e044a155c11d000a0aac6b483c702250aae08e800502d60aac089cfc11ac22c2c0898cf68557047467b8055007e0f141e48d631ac233ec5858369097a3cca08ec005053e04741db82ab1f820be61db829f08ea1804110c06104410aae1db82f91fa2364c1e082aa85f30edc7e0411d82d2015401f82f9078e3f0467d808d0b7a1aa4317811d065e33fc17c83c702d2015401f829f1f8233ec04685bd0d5218bc08e832f0b721ae42ec85a308ea11ec73f8cb71af604340cc8fef026a04e466c8f4518b9047614f8479084a00fc08e8d8285f3001414f857f071e0be405e8b0d0e86028c17e8fc885f305a402a803f071e3f0467d82f90119338e05e8ca0996304e476842f999f6001414f85430a7a1334155800b0b761aec2fa85cf02d2001402a82f8871f0f2467d838f02d2015401f808d0b7e1a4c33280050a8614f42668cb119bb342c23584271a0d32c6002800b02d2015401f808d0b761aec2fa85cf000a0be617c82fd0372329667181228227150c29e81129943017c13980a298a701841cb45b38b660492155c5430a7a15fc6c184cd17b62c345ee84f705fa2f7c68e82730555313601f808d0b721ae42d1804b00063b7a155c57f00be08bc15580a28d8302e40d5458f800a15fc7ff438f800a15fc67f8b0d05fa34747da8cd9041e25e208ec37f070a0d8c1b48d5b1ea6362a089c4cd001712f45ed4005853e04740058005014a02b405780a7112e0e3c626827700b601261e380a2800b00143608112800b001408e8c5300921b0473f8cff196e34d40b1858f1a951b060248005023a0a7c66e81110b0639fc13b80bd0146016c65b8d7b18ba056c08681390d81314e005804902373db458541139d8a0126002800b1ac1001608e829f19ba11e4212800b00aa00fc089811b162e2c2c76283c11a5e359c44b826502c6043404685b90b7a1ae435485a30c5e0124002837e8237044c66e800b023a015401f85430a7a15fc6508b0b099a0f041978c530c5e1aa42de808d02c6046c1c78e7f194a12f41088928994333746538ca10772047414f847500163d8c04c82850442358a653c25d1ec53286089811d053e337423c842500aa00fc650808d0b7216f435c86a90b4618bc1bf8363000a0da46ad804b1a6e08446814ca1801604740b18f63050a225e73f8cb08227047414f8cdd08f2002c02a803f0afe) (ReplayFast.packedGroup 6 0xd7c003828f19de32ac1438d3d0082064214fc0051872002c00382d3051e0a7c17cc00518290a7e1d68005183a0a540b48055016201041de808d0b7a1aa43178005078e11e42128f2318690a560028c44851f002c1af8005182a11cc7fb422f80be16042bf8f05045d06461d6816900aa111c5a68813032a0644233808d1f1a199210ec0050afe31146108c1509be0bf46734007843a001c13f828e843b1604005800700be09fc2bf822f046606f412d821d01663d9a10ec00b043a001a147c09f1ec5087602f827f0afe08bc11981bd046a085c0cd83ad02d201541698005183a30547ac8c6900820d447694007800e027c04e8f62800f001461c800b053e011416982fd1cfe002c1d6816900aa00142bf8c1d08e6310402081b90776001c35d85bb0bc61874046821d0b4e2bac16782951dad087617e816900aa15fc1a58fed059e03f405f81250ba61a4c2fc821d051e249a14fc00b06be0f2414f8475008a0bf417c80050afe30541a88af115d60e341ee8ae685f3002c169c00518490aae2df808c853f002c1af8221800a15fc6108c25182a11cc17e82aa823700142c184731882305478d8c210716056c6588c088017046c04f8fc102fe002a10cc0051821048e0028c2c8237046c02f8273024604ce05e804882473e24005c53d0a8613340028c1d188a30d4239800a80d73cec035411b808a3e247878087800a150c29e857f183a30b461c8c4505fa137c26685c11869013e0028c38800f17d42e78447000a30b417e8007194901160028c20800f00240dc81251a06111c68540058afe0a7c0038c831db6046c0308045009e02040438007000a0a7c2bf8c89191a048c645827d068a0d24119834b059e00841a1839a824701140028c8d1912084408d8c95009e02240408087000e00fc09181151e9616647924123809e02040438007053e15fc14283cd068a0d24285834b059e1444110411b9db601140278081010e001c002829f007e15fc6448c8d0422046c02f81eb04fa08cc11a8345069206cc776411b800a013c0408087000e0a7c2bf834f0b1e322a027c007009e046c091829f0afe320a08dc007053e046c1a6832e82473b6c0278045000e001401f85430a7a322464a8c8d042209841698115099a0f0425e8f7b0da23c7a027c007053e15fc641804f1db6046e05780ad000e00147c78c84809f013c76d857f000e0a7c12e8345000a32241308f791919013e76d8045000e0c840028c8d192e322402783bd0235013e1088005192e0164003829f007e15fc0468f1f0b7a0d3c64586a9050a17947a68348808b001c002829f0afe09dc1a283531255001e0028f7d0266001414f804f000e3edc10c812305f2059402283cb08ea3b6c2428c8485f3001417c8005053e00fc76d8c8d1e16327405783c1011a16f4354862f078a356c00f83630b61048e1e68b16800f013c0998005053e00fc0038081011201141e584791ab610941b18edb1926323464a8c8900560844091804a800f001417c8133009e3b6c1d682d3000a00fc64e8c8d19123d2c1e080af042231342cc800703e90b4e002829f007e0f347bb8d5b003e3aec6498c8d1912322c01580af0422012c2d186b90bc21cf2027c2d3009e0e1c7db8edb069d0e5e1a88196870f013c0998edb0a7a150c2668005193a322425e80051a9e3232027c2d31db6013a197c29f015a02bc7758c56809f0f240028c97162e0da41dc8133000a32340578c8904220cbc64c829f08f21094002803f06fe18ac35c85a31cfe013c0868c84865f001464482111ec609fc64581b90772016413180af007e01147ed42d18992081210ccfe31ff23442099c0051efa3e2414f821905a23edc13a8133065d0b4616882d39db6001464a42d19f1233ec10c8005053e00fc2bf85b908f210942fe8061072e0e6c1ce8021003e0d8c75d8c93193a32247a5802b07820e1c315862d0c661ae435d86670c4e16442f4837906ee3e5c0028e85091e00fc7858c8b03723c9463f800f041e0b4c16883f91e9117f610c829f0b7211e42128f8919f63b6c3008005007e32746448c97069e12f41b48fb5070e321c31981b5041e199c2f481f48b7314f47c48543099a33ec10c8005053e00fc02285b900c20e6c00f83631d7632747a583c107021d5431786a90b7a02340538ee5189516e67c482191db60a7c671834e8267160c2bf8132869f00147874219843202847c48fb71db60cbe0028e85053e32746898f68843300141e382f901420a7c6898005008a3e2467d8edb076e028404d80051d0a15fc64e8c89192e3da402c8fb5071608cc6438c4b0366029c627413380ba3bdc09980c50432028a17ccedb1929086605a80b902bd048e1bf81139e02168a022c16d1db6326a002c0050226204c022897882270014089812304320be408a8ec5050e0cbc7b042f99eda0862110c03f1d250866002857f0432334c11042ab86a22baa110c12304423f4417c8d6884430d3c1108d6104420aac10c8113000a15fc17e85b91cfe0d7c5758351196d16e62dc857f000a086417e82ab1a16084449345b982460aac7b2821104320bf42bf8005124d0886155821902460edc14f83b9077e16e46b48d63044211d22dcc123077e0ee4089800505fa16e430f8cc68b73085c2c0857f1b123b9412b8c6504762712155c113055634d22d3cff31699)))) (q (q (ReplayFast.packedGroup 6 0x17432781568987130c2a74897912e096235bc011003607a22d0c55b05ae15dc2d086b69963016c02e858902b60cbc0ae4caf8032025c07e4cab8aca15f2653c099011e0aca652c27b0386081264ec2750d3907260e481cb0a9d326e05e83ee993312f41c24c97806e02d4121807a992b02e40b980a29927148c1ac82b0992309cc116422b837a08aa646c48f1ced322e73a85748963123c2584c8998fe0bca643cb0909c5321628a8c838b3a1aca63fc56505da15f21c8c4470721319e11d8c6698e300ec0794c6780ce16dc58e40e78066039a632c05f04fa028a1d9c3b300f613ac1f74c618b2216922b5c56b0a9d01fe25c84ed09de01fa62dc25f036e08dc10f458f82ee032c08242b785fe163a158c2b701260ac262cc35d02a2162a62bc331057a0c02628c45b00ea057a340c68106c1313e522831913a1313624684ae98970fcc2178416988b12347a44c418636225261ec4510b1503d6228841c81e303d400980f09873188c3464c358c9219dc256852b082930c62a9858a985b100c20f4c2988061082612c1a506b93086336847e983b1ab42bb4c19894612840114c158876105c069815f0306120a608c5df0cc1303613f8c09837a08b25ecc05900a60e8a58bc05900ae2b9a585c57316131abc3464af18512060c1af4aeb8d5e15da573c48f09c9280e1fa844e938b09f417f8f70931f016c05980a292ef004c0f145db832e176c0334975807607a249bc3811257044c025404982ea02ec0244927827e019a44bc55303d11ff622a815e8e7f00ac1c081131fc91cf613b83530d411ce6229812d002601e228dc2790a351c0e06583268da313c41da46bf82ee03f21a0c35102ca0d0235ec17106ae06ba35dc02900951ae622b86b18aaa162a354c4590b151a9e02b82691dfd194e12786528d4b18ac32f844883e73b240f946718ce207da350c0bd1fe91a7e7f286979f5601a234ac03b1d291a4e0bf80fc867f05f413b835305c20cfa347c26b1e6d1a26274858a8d0f0af41834685866a028a340c277030204ca339c1810ce519ee20186168cf30d941bf45db9ea2176a339c2851d1519c679683848cd312d42a7466788ae108228fc51f0b15199605b8155076201e2331c5510b15039e20980e68cb309442c5465588ae162a329c3b300f50d1e14283468bf317e4298415382a6162a327c0f30c8b11640ad45ff815600bc11f85fe8c8708d414f463f9e5a0e022ffc0530bfd01ae029806a8c73010476f463781523cf22ccc0430b3118be02b8fa8872701641c9447380a63eb20cdc217033500160028472809700fc0254047807e011a026c03f0099047e02a811e83e701040f9421f80ae087a090c0550241049602a81248707010c1c1438180860e02033c05300cd0dfe021837e870b010c1c241f7808207da0fdc04103f507d602081f483f301040fc439180b20e42034c05300d1088e02b82228c571ac435246298d621a12312c6b10ca5188e35886788c431af431f45938d52164a2e4c6a90b91187e35c8ffa8b1b1ae42c646198d7218da307c6250c1d17c631285f08c0319cc33845fd8ce6198a2fcc6730ca917d6339864e8bd319cc32245e58d3e1a3a2f0c69f0d0d177e34f86428baf1a7c33d459b8d7e166a2e9c6bf0d11173e35f86808b9b188c34b431f8cce0c7a2e0c6670d2916fe34986648b7b1a4c32c45bb8d26177a2c8c6bb0b2116e635d86288a631a9c298459b8d4214c218fc619063d003e2cd800e8b2f165c00745938b26003a2c8c591001d16362c6800e868302b401f8340823b010408e432d82c60cb22d8c5651d69169e02f8e9c8b1f017c74f40c78076031a03fc05b00fd01ee02d807a872b01841ca439980c20e62119c05f046508ae02f822a845b017c116423180be08c2181c57f060501e602d807880ef016c03b407d80b601f225cc5530971108e2aa8422883f155420f441d8aaa1072210c555084115f62a8857c861315fc18443058afe0c12180c57f06010eb602e8e6a825b0174096412b80ba04aa098c05d02610e6e0028c408717001461e4387800a30d21b1c00518610d3e0028c1c869b001460c4349800a30321a2c00518110d0e086819886833ecc023432f82e23bc2196c055018204dc08f432782e203f214fc26301620d4414d428f890a3a22143c21d0682001a117c6b90b99088602980ab047e00bc033421d800a30a2003cedb000d06460ec8e76800f08640038122823705c408bc2e301f9002e0dd828305a1001e00580071f6e39fc1474087800a0d64614400b8246002c1af80071f6e15fc0438d37197234841a88c90810f001c005835f010d02360dd81e8810f3edc0028c250442319c10e400b800a30b40028c390016001c0028c45000a3edc61082fd022d002e003827500160f3c7c3400b800a30b408d804e800f086409181911cfe001461c82870322001c0058005052a0b4c0438c41077a0eb40b4844702e20154002808d016606a40d78135029e11ec6068467018219a409086230bad023639f822f18e2024c04681af0b7e11ec349866508cd0a3e0028c2108e63c6a143c0051872002c0038005010e307414a82d306960104143800508e625e47de8c68850f0ef416983ad02d20154117809d000a11cc6208c71011a16fc34986210cca0cb4193846a810f001c04380448323013c14f817f0016) (q (ReplayFast.packedGroup 6 0xe247978eff1e2204f479a8a74827b154c2bf8f7b1ede04f479d8e7306363d6c5858f8789a22392585c557161633fa09ec57f0aa63dbc54f8e73150621dc546843b027a33fc7bec4d115313dbe7b78aa29ef73dc455048e389a2238a7adc43b1eb53de61fa843b082e17d435a85789eef05dc7b9c0cb02593dae2978416827b0fd434686910c9617f409e4f119dfe0e247b548a991523c427b5c2171ed53dbe18d88ec917b0c6c45e4f6b87ba3dbc79d8f351eb60c6c476843b1ed6237a7b8c31b11d53dbe54f8a75151a2a8c21d8a9510ee123c272868d0d221abc32585fd0ae62a0c293813d940604f420b4f6b891e13943468f698d5e15e27b2c6ad0af13d8e1898b309ec30c6c4724f5b8636236a7a9c68b0d32144a7a7c31b11a53d3618d88de9e97123c75a4f4983b231327a3c0bd05693bfe2a8857f0752162a76ecedd1dfd22a618d831311513cfe0b8835c9e7b2a7c79dc31b11d13cd618d88c09e67038406f877c8817008c162840b0a9d3a9e1fa8a031d4e1052797cf211e5b22b478748a38636228a43dc31b10f53c9e24781908cd7196c3354f25802e07a2456c31b062622b2790c22500c20aa41ea8d5b003e3c841d48f238afe162c29d83e70d0a0c0a790c2ff025a05bc1af4f1f83b2344a78ec30b14893c6e27b8bac9e2b15cc2ac8a7c947f3b7c51f4f1190e60c5c52a4f0f90ee0c5c52c4f0b83c212e2782c6cf0d192286782831b06262282782c86b062e2932781c273056939b629584e4911f223c736489d9e060c6c189889c9e07219418b8a489dff21c418b8a529def06543b24eed838609ec1194eeb899a1372773ca41062221ca3f9c4350fe53b7e18d8f90911f0c4c18d830d111d3b76189831b114d3b5e13f850a9da3156c51a4e6d9d9639b2766c43b085e29ea765c3170616217a75dc2ef1aa128fe51f831110e139b64308311146d000613180008d4f05a43534e37879a356a6c3c0b11b0d225e2c288968013014c0044343815a0d0a6dec54b06051af605c86bc9b0701046c14d2f82d634ba68ec5551a390ece05b83b299330f0464c4c9584ee325239cc4550e71249e05e8fce8c5f00b4493447384d218ba1c9c3b907250b6e0128472838b071416d4db182f604b26cbc2791f8d1afe0b880fe868f06041a3465381961afa098c0b70ca504be2bf8131003e04bc04f8d5b02f2001a65bc4c51b2d199601b86648e6712f42cc46df879e09fc05146dd8dba36c41088e368dbb08341078dbc8d9301643998e670e7517a637b85e90eb51b1e18d86c68b3f32dc2cf8e6c8bd31b2402c805306321b9c27786dd0d2217a41d146dd962e1d3a367c6af0ae91b2636484ef09da1b3a364c6c90e3a13c418c86de8d9f0c6436e46c986321b242788721162e123c34686231d6a1b3a364c6e1162e123c34686231d6a1b2275bc2bd05d132de06f8cb69d6b07642574eb18a4a139274fc27504113a7600e801303d10b6e16d82069d2b06ec1034c838a2e320c2bc4e93815e1662644c35519113a2e1ac82ae9d130d941c14e85816e01f249bc237053d166649b859888eb0f3c0c0847483f706e40fd4e6b86e612c26dfc31b063a26aa6d4c4510841366e2ae855917fd366662684af091e2e02436c4a70045169e0e185a690a3032c770483d907a21b442381d910a121b60ea81d710d920f6417883d03b620c2157c0b9035206bc15782b51ad711546b54507802e34da282c5050142141a6cbc53f0a6e150c2a481c704ea08125d0c433086e10e45d04d679ace15d269ec4bd1a79364e22d815e9b0f04fc6c34d8b828a01e26c4cee303e9176e05485da9b0f08fc0334d8380ae06e42c8468988a61a226bfc549084135ee22b8c289aef1acc2bc4d758ab215da31cc1b90c7135c61338f3e9ad713ac2c54d698ae6359e2cd86aa8c6f015431b4d639ac636746ca81391b35358e6b18d99027636a26b1c13f026e365a630cc611fc924de0068003126d358624684ac8e7f0d9439f4d57841a083c6df4d4b9a963a8a6a7c211041e38ca6a5c6510cd5195627486548b3316640fa4d418a9215340e64d3d84de07d269bc0f301da34d622c841c81170e0404581f498cf027c04a81ae8b6b0254049850e801309940558f3680030bf411d85b5023e00040048c668b6b175476c85fb0b6a18bc00180669a5f111c0924c6784be319a695c36d0a9d07ee13381fa94d70c4c52048b78bca19823baca6b1a561dd406f88b69a57036407087f894d71ec443680db14d5349e102801b0145348e2bf858a9a43155c2b94d1d880615b42a7452d8a5a0b3268ac48f0959344e68985d7095e149429685751d620b32689c60b0d660b3429485749a2305cc6324d0f822a0a14283460d83b20b34305860d0bae17d4257852b082d342e0ad8159006e01ea683c5e90cf9340e2b6842c99ff13dc24a84e099ef13c403a82568dd70a2428a46db81a60b3236cc6d90dd61b6a36cc30f0db114c61b9853119df17d420a4ceb80b60064008805d01e60572673c5f50a6133761c68e668db30c3436c4cd980b6017c12b825309de1ada669c5d70c15331e02d805d198d1bae18c86ea8b83114461445018a0217047bf4ccf9bee04e46e44ccb891e12ba663c455034a056a661c38d09c132fe1c68448997b10f47544cb98ac20b5a65bc3f30866105a327c38d09c9055e02d80190022) (ReplayFast.packedGroup 6 0x40062018d34982b1abc8008fab08b2305420e84030632280421b87a0982b116418c8c151439400680084590afe13b418c8663144140067cb84592002276c18c8a09182b279c1c68c151ff6280260ac461182a399a800c459086a110420e840310213ffe0888e709ffb0fc420e46cf8d9e1a6a7fdc40308393fe6088844e9f5b060c0ac49db8aa615fc2768e788c4b189432f49a782223f0a438c31313b50f8e1f189a710e12d362bf8fac91bb0c6c46e48f983b6076447c4a57969a295a7fbc1db03b223fa09ec13d1fc53fd64d6831d10ed3fce183830304fa08b27f7c3190636216a7f4c4eb1a4504f609e8f6389d23d8a7d6c2bd1a3936fe6df887490b30c6c42c4f2183ae244a2efc5690a9d04f67f48fe3027a3eb21d7c0a3045a0cd4180413d875e04f47f543af89d2177c79083ae8bbf0aa427485de9fdb0c644f94feb863227d27f4c13d166e0c4c7d64c8b991634527d6c13d14e933be677867c909b21347d64fd383b607644794fad9f5a3f4a426c313063621327eac3731d4d04f609e84e91fc50f8e18c831b10a904f626d813c87ab037c20b413d87c604f41ea8fcb953e3e5e18c8a1c94370c6450d43d5827a3f8c1ea8bdd18060fd47cb4fa99f522a7a791c57f1cf104f626d813d07c70f141f149df8626277a09ec4d7027916861898b26827b3f2c09e85a11e453f4618c8a069ad30aec6b44fc186e630d2750c1d71ced16867508fab0b423e2e18c8a208b430fd41c48f8b0b421abe18c8a0c8b4310ec18c885b08b6348c29d85a10cbe1abc69084d3142d168621d8a0302223f0c18189bf064216827c5cfc1063228344f3843b1f153f0618c8a149f570c645044ea190ee2a545418aa3151a0fd421d8f8b14c63a8422d8d230a763eac32f86af1a42134c54c4fab88762a0c1c48a031cce044453e806d060e0c0c10b85a7066a319457383cd0d1a3dbc3578fd49f170dcc7e8864d08293c8e09e83a493bf0c644ef4b4d862a26aa1d2c3a513c30c4c18c89e0874b26b418a8a58827b0e9415483c5027a314a2efccf7044a3c8a09ec3d5027a33da1d2c5df074a3eac1ea80751f160c4c7e08b4c874b0e247d583a51f170c4c5ab43a59f8e10ec1898b4d164e0fd41d245df9f960e2443b8a9515062a8c54683f508760e9453180751f150e961b984150c9a175c2ef85e51cd60e9457381cf00c6085c12c43e387c6314a7e5c31b1f953f9e06d87ba9f9704d47f183d51f953f8e1e28c529fc3267c18e88649fbf085c5734f799ef219f2175c2bd18ae0cc42b382eb0b4e0ba27eec1d912013f6e18e885c8b9f173c3554fd9891a155c73b4fd78576157c2cd4a9d94360c6454e49d9863227627eacd211531213618c884c9fa7211c18a88609fa3175c68a4fcf8aae15d242cc31910b134ae1b58d2a9f9b10c421d8bba9f970c744d64fad862e3eb2427c319109d3f26189831913a53f0e15e83310605269e18e89a693b70c644ed4fad863a26727c9c03900f13e3614482549ef317d420d4f0f863622e274bc1d9106922b65f1842f178519661b98e9687ab04f41d788ad027a3c3c1d7c57f0552095412b83d5075e19646ad853b003e0c1c180817902591bd679d86f49d1f13443aa40d186d603447478d5a880b115c1e2841d080a356a7b7c56909993d8e22b85551a45168615d85a09e2f0f146ad43e5803e356a09ec13d08b601d41f28c211cda3ae478b815c95e70c345794f1798e203cc12d80151dff09cc1194e6d803a007c11980a11ab5308604e809f1dfd305632e8c2095eb0c3457a4b0d861a2c32348cc711d7205721f2c13d1e2e3d8c1f28fb507ca3e4c78b82171ede3eb22fec3130fcd0f967e18f931e2e089410b838907ca17f45da8c150d1a1abc2ba85570d21305667f869189a22eb22fec217174e123c573868d0c463ad44b143e580ea0f941c48691182a17f47368cff09ca14947bc843b09a22faa7bcc07508b63e32736cbf11ef2037c4154c1580ea0e245ea843b1cda15e2348c3890d2217f457384e50a4a3ee4410469180ea116c5eb8bd5091e10ec272868d0d221abc32586010ae6149c60a4fc39f8615fc22d8663176d3eb61c48fad1f213f1e1898b5e9f873e4c2bf845b042e198c7e18be10bfa0e246028cff09a22ffa7e1c57f08b6198c1c48fc30bfa13942478bfa9f8715fc22d866317c13ece15d82cc9f273c5c7c98fa9044a2ecc03a8bdd1f663f061fa8f8a9f670f945f74fa986262d8a7b1c13d1e2e089410b8f6f1ec63c8c7d98fa89f1b0fd47c64fb981be3e127d9cfb31f6b0c4c59b4fb387123eb62fe831309ca123c5af4fab86262d9a7d4c2251e463e461898b4c9ec704f41128f171f223ea47918f629f530f8c1fa8f931f2f01d45f78f8b88763e2c2bc4f9388b615fc3318c029f23089478b8f2306262d2278bcf6f1e2d39b63568f8b0d1639b278bc21707122a7c5418f170bfa29d278bc4e5091e2a522fec07508b60e2434885fd140604441e28f9087cb116c03081a507ca056c0938f169f23356c0ae8f8f803e005c0794f8d8aee1ab4324865d082e280c069811102b93e2e22d86ad0d6a19243008c149edf116c2bf8c309e47116c03083d507ce3c8c09380a2827b04f444dcf6f061a0c6c44d4f6f90ee3d6e1888a449e6b15a42164d67892a155c6b34f2f88323c462fa867c9dff08cc0108d5a827b))) (q (q (ReplayFast.packedGroup 6 0x2ba6524830d15d12ca6067854e8c4b18945944dbb96fa0e345ea4625842608346db45a78c4a169a497c30d125d340e1898a6295eb2bd457f4b979a0615b45c5c54d05d12d0e3f380df166d2cd6409846110212ca67218d4f1b752bd61868a74953b2bd452c4a6f88b61b42518c2f505d1288e2ab8bc8900b07bc51147d789622d922fec5fd0f751a1619986848d5f11542c545a78b4e2cd2312c6250862189421f87d88bcb1794218843f1009189659484390fad17963fa84391715169e5a184330fc90eae1d5858a8a63153420e44a58d2610b20e5c06d07d2072a175c5591799072e0e5855514dd0ab610b838909c90a9624784e083973f2c24782eb03960ae429d82bd054a0ab425284e9206e0c641fa848f146a14c453142ad857a123c6bb899f136a156c35742a58afe01b422a81cb0a76162c15e848f05d613cc2528319073a2a720e5c48f074a0bac31281cb094a35dc81b85e506320f7c53141cb80da331c0d28c571f860cc42d3812706be0a94156822d03ca072c1ed90148c4b0e9424782eb0c4a28c47518625146201b45cb903697630c6451a4b978bca0c6454ec3dd14c528c62478d7709491896312806d034a315c198835f04e608b480780f3802a03cc3fe45318ab614c250dc31314612796808902889630c4c55042eb93ca14ec1758a9d09d23fb45518a1b1fa22e5c7fb84b0972f0dcc5c44a9d93ca14ec537c06d08aa15fc7c58bb085d73e2c1754a0794de2cc24f2cf8b05d62a747c582eb172e281c2f289e5063229825d8c4f30b152e5e7c582eb00da11542bf8bb116da2e5c1c683e907ae13cc6298d850b1512c62588f9e9f2f0c6453142eb85d601b2537c31314dd3e2e1ee806c9dd33ba462642eb88aa15fc1758662977711642104815902a10e45dd4597886a3e2a036c06d0b2e17e27c5c441101121b621a8b8e8d5f064447a44a59d4627d2162c4a510d901b6162806d0d5d3c8621c881e858b2a34036c06d058a10ec2208f2106321e5480087928f2b110421a8794858b0b147cb8f2091e70c4c18c88f2858b3c84036831905893c860368f2108821eea790ca9f135a123c036891303ae35a2750c48f1d4135a66b484ae95033e2c5514a079502281a162c2c516153a8e50483f5135a32c44df4e7592260c644804d77863229d2036c06d144201b418c8aa295030c6454046198c3216ba6b4c5d71aed2c2e58585789963156c6b44bf18ae62c2e73a8cca900f10fc218880689d313a479144b19e2212c2232c2ab0b7e1192036c06d141a280618c8a8c8c4b007480345f196162fc2175c4db09e501b62cb85f90b2e0e940368fcb091e0bac2a885f1063226fc3d082bb0c4a136c18c8fcb091e13cc6918a0108b2037c4fa46258632116c3128a0186320ebc48082cd19a63ad2312c0d301be30a44fa45f19f960bac51a85f109b640d22f8c9ad075e244c1488ccb0cfe17c410a81ef09aa2a62036c59700da17e650a8319152901b61d282eb207201b47e5848f207a189418c8a01137e1e841fd82bb0ac217e4751462594fa298c1fd838d0c4a4082036c3a50aa23c8c175806c875f0b1418c8f20858b3f744d6406d8b1e04040818cb100da0074162809d013e0eba81ec46119ba0c64500503b885e196281cca09206f0c64541503595420c6450f5033852e1452808c313202140a68148a54a0632d7c817c313152940b627b8a98a057075c3c05029863227727efc4950abe13dc755c1ef098135161e88d44916f22dc2704ea788323c4468a43a1871a0e82529ceab13b32764527487190e2294a2f2c38d06e63e7c753864d022217947ef83069d570c5475550279e2212ca812c15902b6408e01b80f2a04329f43dd8a3519ba3a8a782c5571e0a33fa80fc2971905407606781009a97352c23f4e67813e0fba312c6251ccd405e1e58c529fd70a4428b4fad8812153a5bacfa516ea321c5ca4eb185be0c0265ec38d19fd165e26c8596961713dc5f549db87960e522cbc59713b62a0a575c6b30bc213024edc5971546276c2cb8a8d153e2bac21d84d714c60e345508b0b1ef930560888fac95d7305453a479f81be32f22cbc5971f151b9621e879e8b2f165c7d545f7836e164c2fb8b1c8b2f276c09a8feb0b2e1aba330c58d0c4e0de22cbc31908760fd417b89e10cc2405c7cb838d0dca26fc15d855b15d615dc35686490d46105420b849b093a1b9c32f837501ae165c75884491db2118c08f4eb186320fd47388a1c8cc30c6421d83f51f86315c0888217143a279c1c68e710cbe198457585e51d613fae60a8feaa02f0c644f34c8787ea39c22b5c553093e15aa52bcc870ae9277e4ef8a569f933f2480b4fed9fda29ca038c45b09da005c0388f16a0372e8c2208802a0330aec2ad82d4a02f267c18a8a48a02b073411480a2a027156c2ab8ade9e2b0c544cc466b892a13dc271444d88fe19ac2264c1589b2305266eca8308c229f260ac4591ff630544ed8aa30f5633723d7c905062a23ba3d5c7ab0f5e10e453b4cdd95462a3478a86ad0cba2a7c5418a6319ba29f2808c9a9062a29523d5c441086a1eaa807c30106be403613980b505650b0e181830500be0b0a4ffc79f086e27fa805c05d00be0c12804c08f012e06bc0ab500782523fca161c2c3058a008a802c4a30399025605080950565400e0ac815d016606ba78bcf170769) (ReplayFast.packedGroup 6 0x1c0c6e341c9839208ca84fc135025542760b282630c3d426e02b82691e6d338e13082671b9e338c6e65093841e37441718dca855f05cc157507f86b2374283dc2e31ba118e602b86389fcf015c02c8dcd1bb20f146324fdd84223652644c4bd07823cc46398381001a34f2263c161098e371c19380cb020637140b48c891ba5131e0b186531b89130e26384c2946f27041878315146d0c8e56d8b5f06462c5271acb3716ae10ec5b3479398460d4461546e58f261b92718cf33100527061898319061a2702717ce351c5e098c7184e3584be09a471a408d8aa6023275dc2cb18ed24a6485830d12512f8e2a88eba91230ca430dc5510aaa224430d842f086a29ca30dc8910aa23f7430d48918aa61544448861b08622f8c0ec89809123154c2a88555085e10d44484fdd88622a2a7dec30702f20c027b9c7771172037c4374f339e663f9c43b47858f0a3dcc0ca818b10693dce49c818910751e163c28783031e1d82398c9051fa624ea392c4030bbd1c8e391843108761cc2391c723086a1c92785c3f30862105a73cc4ed1cf1191602d805d0c8939e622b83b4916f11442114449871a22dc2244e178a9a3e726f3c4f11cf1333e6678df28277379c70b813b1bed37a609d8de88d0f017c02e86869a0f04e40cc4c3190c23ad441a4c1f89de30c2608c4ef1e15303e12c8b43816a01e251cc553112f13bc69148658aa621923e0c3731a291d9e3d187c101c21d9a36cc53b0036017c008805b1f3a225c36c41f7836a083c0fb4891974a07644b0487591be07644224867862e219a1d3c3a71a0e12ca432c24b03c9195e780865686532d0c084810b0652304a30dc5530aaa2e6c4ac81d914d10ca65a18329087e110408581090a6615442aa8539184e0bd430d8c11171a39fc216461b9686042c6138329087e05c42a882f50aaa186c4328a671ee63f7460781191471186e2aa81710aa20bd406c8f73061a3f744484329821604242a8855510ea41fc8498a7301ba22fc609834b0aaa15445398553174a25840ec8c27182e0bc41aa8359059e30ac19481451f7a303c83d8c1e8653308c13185530aaa15445398ba512c2076460b81e5046a04d460380ab00ce0c342d7861b065122fe2a888bea0ff154460888bf85ea309a43ac875117d30460d28c129687426c3dd85551006204421d881f01c21df4209909d08be103c0698555102630440d28313168530462c383dd02be41fc3f8806302220e9c608844aa13b14cc29c842c8227044c827509b8aa220b284cc2cb1fb136260d2848890eb154421f80df01b621d2319c633036a09846c45097836a09840fa509594ee0c4c59c50938aa210f406f8a8a973b2e7422087fa917f15442aa8a731002036445f5091887610fc40b508f917e037c43a508d887610fc40d4809887e202259acb35103d3aae2af8eaa94af125427b8a568d531554354508b8aaa0ba40be8b291a3a03fa61acc35183942260a3903e9eaf05ec7ab508791ea0a5c4f850858ab2118474c4f5388b23d4a841c3fb197d42062ad8574a087017c13f9042a0ff161c0ac4de3827e04dc6f14b8b8a822e2a399c3c10e6541f613f8232a0f7085c08882fd060a2bf283cc457084537d66e58df5027237e2488c36503720f0431f48ff930e24440ed88fe952707540eb8a928d9f1b3c28b450b850a142a83bc01d01d941d601280668d6311443585073821a058c6c344c5898a153a838c12f043141be136861ea0db0da41dc8380a0d700947f2506982fe040a833c1b503e939f60bf8e7ca0cb070c13d820281fb071c10480cf013a03f2831c209013a040a830c2750569400e8018cb782e20562610c0cb1841327665b8c9d0971417e1e1847e8a070f0c281505d80820b6282dc0c3020127ce0be810293d30a2428b479393d21e5c21d87928dcb27cc3728a0a93d3110421f89e89ea739a420e44e19ea61382746ce8d08593a4e1308e92a0b319dc32484b320af0b2c20c4ea5860614ec182805f1e4613c47525055809210b2794c03f1e51071e0e38206a0a70efc33c505180be09ec051504f87720da41bf469f873e1a7a1a1c47d02ce0d0a826c0cb1b611306057804a83e307c4260504b878206d431f4d87815a065c3c4c7891fc935fe2778d7f097100b60168d8694df01d4537504989e23c2a823c4ed09713b2e1898eca8c5f02a431746bf81861afa777c57f1ddd141e1b585068c7f12f431f8d3c8007179c2d48047000607d2822c2a70546028a559c6770965286e50d8ab2a08702ec7b3504184b609641518232a07f315c198824106bd0ed602d80610769000605580008ffb06943fe503d87ea106281cc16f1d7140de0af815b018a31c26d6cdad16cd40d604f8c53000d3eb601181290585366e2b68fac9447366c511502988822daa810c30b133527fe4ff8a0a83d70b4c0f58344a02b15fc3575011861a2be27cec05d00be0c1a7abc18106053c562c58f9d02b539b61898f14984305dc07f41eb83d63d5c11d80448d2330847368690846306f4118500f82f23ae24bbc01d12ed401e19882f09fdb0e6425084b89eab0c3c7aa4fdd9f860bc213ec27d04653bbe010801d1d723bbc04f8fd19ab6001a7e5c36b07293c76174817d01fd2a7654e83131e3916862d08a629d47370472b82111c9d36b6591832315c9353e0138fe48c4b18946d68d4f1c55)) (q (ReplayFast.packedGroup 6 0xa847ee8dca823b0f2402380bb1b2a047410882d19b960a8614184c91a4d04760d9851907920a841688dcd0b4604746e5828321450b466ca90a70095047600c8f13023a0b3c19342a1808e410a111c51b0992372c6ca84bb1bb637540158dd11b2e1cf46e38dd3015a176413685a3124e3c4c8338dc883cf41fc6e341b19e02413c21281618032360a099c0bd126d04960308dd90772375a090c5dd0d8a1762040c3cb036100666eb81210102377c1418dcb026609fc6e682791b9e3f7408e82cf008e040c09080811bbe0a0c6e5827f1b9a06e4168801304f2373c7ee8041019637141428dd305fa06cc06683090032015406780bf003a3124623909302c204942ea8ed90bf60aac23983bf046a37740f3842b0cd1058609080811bbe0a0c6e582791b9e36540b085a5031b429c6494161824202046ef8279050a0334065827f061237146e98dcd05fa004c6e782831b963f7484981b905a23654050801f003a3d0c2dc8473044608d40f38d5b095637646ea8369071a00ac1bc4133824202046ef82831b9601040658dc504f2373c0d9801901420154168801f18e60e4c79b4081803204840658dc500aa0b440408dcf04ea04cc6ca8dd71b9601041e08fbb015a05846e341338196371409080811b9e09dc6e982731b9a0bf413a8dcb03720284168801f1e86088c26f82a0810302046e5801d019a033c6248c471ba20b8c10384cb098902067ee90a50366006402080cb1b8a01541688f371912375a00cc1210142024c0658dc505a20064040816b02c605a46ee8dc71ba619cc64a82811bbe36546e78dcb04221ccc6eb41218266376409083e48267375c0998ddf19c6372c25e818d0032011c09080a3014a338c6e582d1077216646ca418d8032011c09080a319c6372c7ee80bd1b9d04ce09080cf019a312462384c30a1d04860908dd319c6372c06580cd07ce04cc0c68fdd1b9e3744183833e831b375c6718dcb07ce04cc6e683b70082032c6e2805505a202fc0c68ddf079e0f346ee8dd902d60aac76c82fb1a5d06360dc83b7019637141688d3d097a17ac31c863502d606346ee8369079637621f3c1211ba6365405780ad1b9e371c1eb86bc83f71cf46e841338242374c0998dd105c2131a099c3b719c6372c02080cb1b8a015416882ab1e6e3b6479881331bbe375c25e818d06ca37520c6c3b7070104ce05f801d079e0f346ee8e8b1bb104860658dc5019a02fc00e8321024204cc76c81fb079e0f340c68ddc83f7048406780cd1892311c26181fa87270ee4150cd5b1bb107ee00f812103f6032c6e2805505a205a46718dcb0082033400c804701460a847bf85fb064202fc00e909f1b9a06e4353831d08e506366ec8d2f05fa0632150c2a11bba0eec71b8dd88543375c15083b91bb10a8628483e713b504ce0668121019637140b4805505a2338c6e5804103f60aac00c8047076e028c3188ddd0c06179c190801d017604cc6e38dcf1b2a0d4410882a10a22142425d8d71031907ee00c8047014a3d9a090c0cb1b8a05a419080cd017e006400e80471bbe07ec05280a3078e0f146eb8ddd1bb2111c090863b0726063684f8dcc82430f1c6ee83c51bb2111c0428ed90b7e0484233813508f606347488dc683f7377c0658dc502d2338c6e5804100aa0b448528f371e6207ec2128c991bad07ee0658dc500aa0b440b48ce31b9601048528f7f1dc607ec62ec4bd1bad07ee1908ce31b960334065801d008e427c6e68c5d03f542961e08dd6a13f0c0c1194ce3a0f6338a745cd2f05ee08ca671c01d04050b46671825d003a080c67182d11bbe09c485042d199c6097400e82d099c7372c1378ddf008e0f246714d83808e03fa493c5a31e02169439e8dd31bae37546ed826d06ca14746e681b91b0602fc49382791bbe0f0425e8380924f14746e6873d1ba6148c2d485bb0b4617cc02386a1124e3a0c1a582351b8e2c74239810d02ca0bdc6e2909f032d1476139851c99270844260493784f23d9a488c365078212ec1c086350b5a00ac2ec8dc71222372c0b08fdd1b9d24461b283c109760e0431a85ad1e62010c4888dcf015e084c6e48fb105c6374c83284c721363732488c02b0bb2371c0238c49188e09d474545d9815a04347f241619b2a02f40238c49188e372c0b0820f1ba237246498359049b093474081ae82c3148c6e58dd11d0609cc6e689111ba9011e6ca804702fa374a023c0471b96058404e826d02ee05fc0b88dc51bba371c02a80ad214a42a46e790ad126e17648554937808e372c0208161126d42b61a586a0a15342940b88dc7015a05fc6ee816106a242a4855c19d08fa376a854c1711b8e02b40bb8dc500aa05fc6ee80471b9609b402081610bb224de30f8631877e375a28ec241124d06ce0578d94808f365485290a702e2371c056803f02fe37740bb8dc502fa374c31881610122027402385a30b561b142f9860520f6080c83281b3037637346e48937213611cc6e783c3046a0acc28e8ddea14f00ac6ea50939b9a37246e78253046e23c2318c631214a3652760c2e31d8118c604e8d950c621a7484946319b2a12ec2648ddf1bae0f040b88dc7015a1cfc6ea4469884e414c23485bf0c6142966ed810d02e2371a851c4c90a1104160be8104a12708248498dc8a0cf083c83350a185ce374a764cec900951c0e0b581671b8a) (ReplayFast.packedGroup 6 0x333c09d813f026e37824bcccdd151925d602980591bc90e161e0838492cf0e347ea418d836606321bdc41300660dea23ac55908e924de599831314e124ae218843b12cd112624a84f708910a0e3248282924f155c52b4911807207a210fc1b904ce087a47ac5f117d90f361e683948dbf017c36f48999a422c24335484b86360c64425486983ae07644d6480f976e10f45f9480786e63de414f480180ea13c478b47fb8c2e152482347f788763aa23face3d1cae083472747f3892a3aaa3f7c0d30b81094e02d82528f5b3ccc71888c101b229d2232c055088e0eec232422384461fd407087ac8f731ee484780db01b229ca3dcc8010ef603843dc47eb856a094a3f4c43f205101ae055806a84d309b41348e408f372d741898a908e7b3b9c186831b113119562aa86548e671584572472586262a7a381c5591771195e0b18656824300ac09041cb8aaa1c920b4c4ab039500060b480008613114c18446d384864032353c2471d591a7611a8a3683d73c240f5469b814e41aa340c42720a519be2b88a228cd3100c07a466182ee3b5232cc2c1165102ce0598d8a837f00ec0df46578152341a31fc23b20e914060b68500858b03ac07482c48c770a04104463986e610ec61a4631891a40ec788829e8c5b13ac354462980da180e2788f228933123424c866083ff19bc6ba41cd83fe07322ffc681184917ce7bb83028bdb32142ba45e78ad2100c21645df88aa36222dac4f11a4516661b986591e2212b20e0c1c1096a25d2296cbff180a13dc601451b972a10fc408450f80ae3d7a285c32f0911142624f85de8997030c252447784120a04180440f9c820bf47234215881e11dc4fa843d042a13643cc4215887a085421e8791098b0c4c3c642159d5e1e3c3c6877f09aa08540f7879a842b076426585ed0429103e262840f08ed133e18689ce89972acc20982d0881f10f420744c78d3618a4755440f89b213543cc877f0f360a5c24687911d5e1e3c2af878d03b23ad415d8c450cfe103c30782cc898b144447a908713a611dc26c84d51d5e27ac4f689b5091a157c0f7899f1d6a0aec261c675095f184416c447788f61b9223ac43517e1119e21a8d7488870c34496442b95420c3459043e787e6156475943cb88ea0f3c1f4850a821304240734393804a00bc0188dae87233dcc1c880db01c21eca1c8c7fb01b229b203ec0b300f90dfe1df847d084e0dfc32b8442868718b42d2837f010a3f92090c12106850de61dd839086db00ec01c815c868f24ac827434186e63a9a19fc0c502590c960b7812c80f300dc03c43098a6614f474342fb86da0e62168c6770c1214b425742a181963f0a14fc37309590a760ec897884ff2f54541855717b6156c5678559177225e414e829f17321704069827f1e3e2f5a13fc49f04fd0a7e21f8812853b25e42ab8bdb0ab62b3c2ac8bb90a4a15e435686770c923ad45eb849f04fe2e6414180df10250a0e293841684ff2d34586424d89e2096a11cc01f002e03b2111c223116a0364533422381b6037c43441b3974206cc21f8441171907ee8488b9c83672e845df8ba1087a2e4a0d8c1ab01720d6a0c6c18d103a2004217880e831b063440387f6831b10ec3f941618fd21fac21d87ee824b09942ff411d89de12e208bc4310cb102264dc8319145902060c08476808f15fc35440198a9614fc174400d8162088a001c081017a375c6e780191b9609846ca821102c2109402385a31e023c4c00181f5001a0e0a023cd951b9e00640c68dca803300640238116810302046eb4003897a000a040c0810007000c6ef40819b2a02240408dcb04c208440d98732810304941408dd304f637341418ddf04ba02240d98d9503f237240408dd11bae376c6ea89110239020613d8dcd00ae0a046e982831bbe09740d98d951bae37541e083650056012c79485a302da059478081b11bba371c1bf8dd9090a109404041f980ae00fc0148213046e06dc02585a30b5617cc3028c5b163a079c14d832509f2187a092c0891b2a011c78c8dd91bae04941098dc91d823742092c04703f237741e3905101463734001812483f30ee402c8089036636540018ddf04ca07e42678f29097600a434e8dc883cf097c11c40898112373a092cddf09be1b4a044c1251bae000c6ef80891baa0d946ca8dd50056376c1e083810c6a16b40f340898a4602248308dca8113375c2918dd506ca000c6ef83c1024a365401f838104fe3cc40fd824d056a374c6e38273015a0222126c5231b2a011c6248c47041e0ac41268dc884ff0f0431f904b0372372428e8dcc822f045c6e841e78bb2079a092c1251b96000c62e8dde824b12ec09241f783ee00a47644239846e0a72111c2651e6d07e6381816d2141049683d8e9e823b09940d9811d1b963f74399411d85c63a52044cdcd02ca426a001c27f1bb6375c25d81251b2a088c6e783c90a32047411c8dcb042209846e381b3021a3fc40018e930b4616ac2dd80890c623c4c302829f1bba07e41a58351059e0d1c6e9427f8b6a049211cc093214504961e4804705a2376c1118dcf054236541308041023a371c0d983c9008e04347f885ab0c0a3754015823904fe374c051812500ba058c6e241258792011c0518fe7024a3c1a14fc29b063a065a13fc10d053e0c741a04239850a09fc6e98dcd04720a7a150c3c9008e))))) (q (q (q (ReplayFast.packedGroup 6 0x18e62ad85730d5a19dc19188a3199613ac67181ad08ea21843d28a4d0b3f062c714447586363a5a0c3c55b0ae61ab433b8323030e15c41798b5f0ab615cc356867706461a2c2478ccb039e0ab40c883ff97c6354c6b54191891e156c80083fd03222934523863914910ff64998b2912610c8e4ec8ccb1fa61cc40eb899c830f13ac2ad85730d5618440c383fd149e1f741be82bb008e0c8c16b43fd89d615cc356868b0c9219dc6658c8d03a60ff45258a47022e29221fec1d9059624cc785893483a71ac42a280f4830f061c3ec87a50fba1f6c0e9878286fb167c59d418789a6061a0fac55b0ae61aac356868b0cee2c5c6658d15006a29640f8c48f0c22156c15d8cb1032241740fa8934830f061c49e8b3d16b229445a881d383b211d20c3c55b0ae61ad4300849514b2074c0c3848283a724e40c88b4e830f156c0c9818716be1ab433b8ccb1a2a00d43458b170d6617840f884950d5607647eb81d30d9624d41ff83fd06fa3bf2375cab1156a348427b88990d66085c2ce86eb04a933be18b831310b9338e6a986b096971f8c7dc8b4a968f156c2b986ad0c921f7452780df1d522d1a451c8a3149d32e60c98ed2996f0404081858f13e6033400e809d213d32365f8848f114b073c156489f8206163c82d8cb68b3f2cb42cf8a4e89ff040c82d8171101113f6528831b114912fe525831b113d0df624a84fd06fa12fa0f8c49509fe07c260ece69044e3502580c4591471026e050809a8d3f029c34f484d96022132256c43b09592fb622d8bec8e671564399463f814e18fa285c0fb0a1525d602a8974881715fc2054507803e141a0fcc25f03f1026e04d90548d3f00c434f4afb81624272234c3bf08d107de10781f695e708447494aeda0b63072542c16914a526c618c89b082d305a434e42ad963a0ab4537486b862e3bdc4354893991a2a7a3e7c7cf086210fc3e847cf8f9e10e457d47698ed210e44494a6b802e338a0fac3ff03e915a62b489598806132c61648f39b36256441947af91e61eba520c7e306261eda4e6c06d139a290240ac06d13450c2e1858af314a90c2e1858a6a8bc72d3c1898a848b2f33bc576830d149d126e2cb881483eb184465c82d9036a09b40fa85e30b22126c1fe859a8e971d5c58b874a979b040482d84071b51266e08189f31e7d217e5e683fb17bd211e4cd8847061e217a6e5c31b106d213e18d884e9b73420c5414a77887610c453b4849863636e4424488b8636222a4e3c451138d311e2bf8c469b930c341898aee9b8f37d46f18de91c3121b67e6886c9593155c5644dc581be1f32697c5491a5e306265fc3f5197d2cbe5d3843f104123be5d6843f104d20c6597843f0fbd20be477882f063220c2477c31b063a23ba627c459138d2c06036869c94773d5462749c78ad2100c2658c288813007c20484a493832b6421d8ac69347271c51d830f13451a764e0869d20422672280c3c30a011f4e58084390fa5266e18e83111335370e1b98b269b730c647ed4ac98ab2156c5644b8f971e09526d7cb9f10dd1ae627886b89b470bc46124a4193520c3c520450b88da142a6c5c8571b160c744394835920a0c6c41a4d9b86220c3c41749c7861a0c644e34d97834a01b205ac0b500f134666528d189b2b00e401d815e8047008c60c8d9a9b170c6442b486f934a0c3c18e8a3d00da21ba5cfc319061a0c6c4e4806d10a51ffe8468b9f08821ffa4e6c319061a215c03689cc9b1315dc35686490c12360e7b582cc92470c344914d7586620bd269ec09d01220aca221c443121d346668c820492570c6c421433d92560cf20f5c1eb000d34be0748bba96e310ec2188b709a4f24e418989089a3309d412a4d07863620fa5c7cf9304ad20266e08e13020e38a23fcc7f910122e3a677c30b062628ea50bca17061e2c6a481c33706bd23c6481830d063223c2481c903061e23ba5cdc30d1529256618e88f0850f0c6c48941eb850e07aa436c86d17350cf64aa843512b10cee19d833d0145338e0398f1699bb244c1898942858b11642a482c50841244612a891104ad2f0618989128a37146c21884391005204666e8bc10882204266ec4351e4124b642183111259333e7bb8fc28ff310e421887f899332a5464ac30d1629322615e8c8598420c0a32cc6591e3931ce19c80a298c30c6c54f4c5d81a62eea285c4510a16170262dc2f10bfd312603a845b02b517fe0d28cc70bfe177a1c4c45b07111a961fd86a4988f18b403641ff886a07fa622c171020511ce239815c986b095412c80b50569307632990028d071a2c34141ff88c207fa5f6c5b51f151576246855d1dd12efe17089f2974314ac14f4b9d89e2198a5c6c6ad058e1a8a256c3730c7214942938cef09592ca67e08c1c961310fc584438980ea29bc0ae83891ff12c76278807504b1197e7b4865e96133f047b245b7805602b46304473a072057a11ec2df20c900be017823d036e019c2db8472855f0d5c1574aeb81723c0a559c0bd1a312a4606180fe89eb13d42f64a67886a421252bce3f1b86083c72a4a37887e036c4034a2d99162a7a511ce051b46083c6fe49ed89de1aa24e7c557139d276e27b8a9e939f13dc2f6424d80ea09324dcc5630af912662468aea892f125c24c499f842636e242bc857063626a248ec5570ab62472211c459084504ee27b8512826f) (q (ReplayFast.packedGroup 6 0x1dce4108bd71f0a2e9a3b7c7f1100612b440f418f831e1dea3b6cbb51e362eca388c71117d517c62f88bee8ed7303c12a4189831606245aa418f903a063c3f247478ca63ebc18147358a5a397a395cfa317ad1c8e391872b0e8e10bc39a47618a5a343a398c43f103d1c9627b8bf48e27203c416471197b611845e446eb97e62f842308bce8d9b404c2ba46cb82c63b6c10c46b1894a007c7464137826e358a344cd9f041a368209bc137041e371a328c6511aae36cc1088e388ca339144cf8e2c8c73024c04e81aa8c3b009c01280028bef02ec1f744c7898e144a2cfc48d100d13fe73c8d2e89fb2f1421c8820898b155c0fd42c5858a2d32070c85501c227ba25fc43b090512c65d090588853144c241847f0a2e417c13281671df10e2675480d307110ff602f805b04b10df624788a519950a9658b82a515ce09ac2fb432b96d610d45b4431794ee299421a8a6883e3123c7fe859a830f164c0064169830e0cac0c38169087e0df40f88b31062e22ea0f8c37d03e205a422081870cd2318446b437d830e05a421f8a07200207c60b48439030e074e3928b3e830f074c0c3837c83a7061c0b4843f03a607c4554831710fd07c60e981690882061c55b81f10cd20c5c44241f188720c5c44041d382d2061c21c843f03a607c218ac0d3084507c655590011551061e0f88169087e0ff40c38fc883e3061c18a81f087fb0ff43348bcd07fb061c42643d58eda10c43b741918ee610d43b7418787aa06440c343d5832205a421f889d07aa05a421c819107fa19a4189886687fb0f540b48439032219a425f43d582d21104450819187aa1eec189819087ab05a40c883d5087e0c4c53a43d588b205a40c882f31ff60c4c3d541918fce05a421f819107aa2ba20c8c169088210fc2ad857f03220f545248b2b0aea1acc2f08f27165a154c2688d6b10623f7c59943d582d2110421c845905e63fec59c419182d210fc4998169087211647fd893482d305a450d816903220cae39287e083230cac0c8816918c2229a195c1690e4906460b48a9f062605a40c8887085af0c6454f419182d206445ad8a9f0ab63e544f68b311f722d220c8c169153e05a43898711127e156c2b986ab0ca2184435686490c1219dc15d8eb503b20c34295849109263ecc1ea80d301ba03545988591177618742018b3f05b20b5c214826d02da0caa0b4c16903220df63de83130f4506460c881691cda26c4512419186fa06440b48cee86fb06440b4887b144906460b4819103a70c4c51a419182d228940e98191155e13bc2bc86ad06fa2aa406f82831b12073c26886ea86fb28941868b011549074e0b4819109ae2aba0c8c915144a123c0ec8d68830f0df40e9416982d20ff40c34169830e06440b4855b0ae61acc2f088351fbe134427e41cb893e072a0c3c187032222a218ac315098911d618987ba83e31e4418c87a4832306440f883fd82d2156c2b986b30bc22f047ef83131ef907d614689fc83e307d40c8ca59030e05a40c8855b0ae61acc2f081f112863f7c2688b6086470a444ea41f18ab62d2c59941918ab615cc0b4819103e20c8c18986b30bc23f7c7be4323832207d60c384b083e32f040c8c45903ea06440b4855b0ae61acc2f081f11fbe0c8c2688a50864721342ad85730d6617840f88fdf160213446e441f1920a21341868b01124106460c38a55061605a40c38319160227720b4cf2d03e240bc2ad85730d5a07c43458313032205a4646855b14ea2ca4531419183220bce3348bcc83e306440c3855b0ae61acc2f081f116ba24ec7ef8b5908ea271c5e641f18322156c2b986ad0cee332c0e7848f08aa1a2c19182ad03e207645238fc1149207d67fd8bcc83e3156c247890507fa32c41f880f483bb096477f825a832315c4179819103e2156c2b986ad0cee07740fa837d862618e20eec19103ba15c417984fe83e306b43c28e2883bb06b42b8855b0ae61ab433b82f3114620d42478c310b3e07c20c8c187032207741be901f14810df6189878083bb07740c88187062621341be901f0ab615cc356868b126e1e6c5948c8d14bd0df622c900115d907760c8855b0ae61ad430086cb1a4d06460c3855b0ae61ab433b81dd032207d63ee8f4b0f4906460c381f50ab615cc356867706461a2c1be8475191a064223acb4716590df60c381dd0ab615cc356867706fa3d2c23a41f58ae2137425d8c4f03ea2d7a0f8cb4f1e9629320eec55b0ae61ab433b83230d66167434586ab12821b3449d8905199632340ee8191027607c21ffc31b0ec1074e3b5831b0f4903a607580e91831061e26b81d3152a0c4c0c341d3830e15c417981d307fe1cc42b8855b06261ac418b8ecb113a15fc594886317c61a22358c2f30d611cc633484ff86261ac21ffca85030e13fc189857105e60ffc2ad85730d5a1a2c64687a70e621e0a3d3c7a916521e9a3c1ca691652296a398c55b0ae61ad430086cb832a120a27fd00103a7156c2b986ad0cee332c0c381d309fe0c5c41e44ff8ab615cc35686771996073c27f46b1835a21ac7144639862e1d920e9c18703a60c4c23a44ff89d6148c65b825488eb156c2b986ad0d1611d43d48b2902d232343d344758ae20bcc27f41d388ea05a427581d288eb116457641878ab615cc35686770ae20bcc0c388a3199618e4078847510c21e9452480db1c25) (ReplayFast.packedGroup 6 0x152408e84511ff6135c0c386cf012a34f46538e6f08f209d4244835917151b3e03e861181ea152408e8611030d172e2ab83919ec22a6203ec0ab00fa13441548289072228fc39e89cf082323941888b1a8723333c0c341a78d0e315c1398d3d1cdd02ae208818680fb135c0c3807d09de069c12a84d1042e3bb432880aa821f0474251827c815715e43568649125a207c418407d830e1b3c26b84d1030e0b3c1fb835b06be15e415e8c571006060c03e86b5042e172c0788d8b07c61d8c49383910006383c7008e0b021e02ac0fb46cf86620fda308c3f71f860a841af81a102590eb622883311f860d7c0d083ad0839069e277825b06620d6c0d3835e89c7116400980eb08e5127e00383530439122e7cc8a9e8837069422a8d0a8823333c1fbc84b108d073615f81cc86eb3fb400341c78d66167403684111399061e0e3818706ea0fdc5808a35061a2a9a1bac18706ea27040c3837509ae071c0b48ae3069604d42bc86ad0d661ad4324859d0c022b645638a350dfa1bec567879f08510fde0c38bb1137d061e20d818707ee156c27784d10d9e0a2412a82171326249c4c6441b830e135c4ca441188220c3418c8b9f0276272a208ca9f027621ba1fbce75030f0dd40e381870ef20fdc3d989ec87f3116408e80e91afd0fde18c806d061a27421bac1c70f0605a20c3c18709ae0dd4268855b0aea1acc2ce876d0a25061e26881c70dba13bc2a987b30d5e061c21d843f09ae1f621bac1870dba13bc0e384d70aa604742a186af0ffd061e36e811d093e122c3db855b0ae61acc2f086ad0d1613bc26b818709c61db410b8f8d0bd9061e2ad85730d5a1de415d86dd023a122c351849f0aa613bc0e387b30f6e1abc1fa87bf030e2de42e78b76830f0fe41fb855b057615cc355861120ba1ad430086b30b3a1ab432486210c1215c420d837508220b340e884830a2e144c23f8bd902ce417c0c347bf97a6173c5e8441b88360b2c1788e3a8f6f1b743bc84d70ab615cc35682bb023a122c3518bdf07ea2ed23d9c54302391e9e27784a3183201bc82046dd94761de418c81c700da05a42ef901708be135c3bc855b0aea1ab4355865d0c221e9c50486cf05123dd419090190dba279c1c68a1c8f4f28644f189f1197e28123c1c57118b51de626b8a9f09a22a842e78a9887ff01b451d41c789ae1de41ff81c70ef21e0c45e8a708f071de455087790636239c43982bb11a20fd46b388e28ef31de43c1831b144e2a7c18d8a2b071a13447828a2e8f07222443e8883071a134478288868ef31e0c18d81c70ef2156c3d347798f060c6c42287830ab60c6c3d988cf1f721de23d9c7830ab615d418d86b30bc23f7c7c347a78aea1acc2f088bb09a21e9a3c1ca9f1226132e2e78f7c87ff222c519422d86360c3443c41c789a2135c11681c707fe132c3b484410f06047424587c30f8e1f2c3df84e10f911e0e0e3822d09ae0ffc26884cb0ed211043b144cb9466289c5178a9f0fa228aa1ffc3ff038e134426b822d0f061ecc08e85490a7e107c18d84cb03211ece1f18d8b0b9e2e7a3c1c4d109ae2a7c41e84410f66173c3db43ff838e134426b822d123a15d435987830b3a11041ff8836838f134426b85530ae220d408e85490a8614fc0e3883b0fea0a242bc86b30b3a212428b8f70909315e4359859d0a2e2a8241eca890b9e2a1a41dc4d709a215e4359859d106e20d4277883b051215e4359859d106e145c495483b84aa085c495883b124e341a41dc31b108120de4878a9f0276242a41ac22d09ae20ec41788370b12134441a841d07e232c45cf849507c520ee4248fdb133120de2688553097215242a1853f038e135c1168571105e1fd4144855b0ae61acc2ce88350632145c42b47f585e21fd241aca9f1b16173c43747838e7224223b4c31b11091ce618d883a845b08b426b80f50a9204746c5422d88a208b445b8ffb01ea15242a68407023a03b400a8783108e0c6c1868768845b15c41788451116e3fec07a85490a9a101c268811d01da2b2400a8573045a081c359859d13d23a8c47941a789de154c69181a1034e0d5408e87391b7920c654f8927072229b47548a7e903f0c3418d8edf124e22523b2c763087e213c7f047638eca0c6c18c87628ecb1e3418e8764903b0c6c4d6417b82f6028a398c43b0e6107f665281fd1869206e3b58079012608ca271c76d09c62b0c5d48eab12bd206640d843f1031206e4778829124e20aa40cc8ef1766249c5da48178b9e26fa407c43f1051200e6528eb0900332441a983008fd728dc21f852516511f96460843f0ef91f867048da5041e37fa3eec0911ccd023e02f805b011e02643f547958f2a27fa3edc2451ee91f6640c88171036173c3e2422d9fe608b41d6442f961e2bf42178b048fa73a7c1af47d1892a13823d3c83711723f7c43f44e189ee0e342704683871a1a0a3d2c7a711660fec45a47978f4a1f4a341ccff0d063f7a2e7d0810b9e3f7a0c8c19108821e5a3dec2a31cdd1e8e3d18b7a8f5322b45d247a787ea0fcc46147a5888210d43e84797887223123cac7950f2e10e44fb433d867a26044b7842f12c11e8e2178b728f370a442f646398c720d7a3c2cbbd087220623c0c3dd0731065622d8800831306243c0819511b11e0e7f9822d067d1e063f28189115508b604e822d1f791dee1b98f2f053d))) (q (q (ReplayFast.packedGroup 6 0x19f42fa811712e2177c2368272874f043c0c3818b03b20e9c5b78d1301be1fc21d3c1a508aa0e9c5d9848f1996344c73b867501a6149c32d81591ffe2e621d3c37302aa12cc356867f0aea183c29482cd074e034c03187fc821f061c0c5810f0666076418d88e9091e344c73b80d30ab21704465410f830e043c0c5433386362112087c10f06362304584877c830f062c03280110886061c20d8c94830f062c0088c95002201940c5844317ee0eb40c38c5706662b6c127855b0ffa034c3b9418796fe2e9c1d68571030e3f0c5eb8111165e197c64343ad8ae20eb2221c0111e9910ae808830d162212b457f42c58486110441182c5189d106e2b882f318b50eb67ba90071e810cce22a8d2304b214ec183830102920d4c75d8ccc848b30ec69c821319bd055633b81548317004454a8a630316091454684ad14ea1eec22085790d6a180423f900112f109160c58011152a298c37c806508aa069454f87bb048a2c2453a83330ab229f428587bd03f60cdc7ba43338aea1ab4334865d14fa122422f8db885e7011c19887db18ad091676882f319160dcc53a418b90ee091454687bb0882062c2bc86b50c02120a122ca6310ee00440328f5b152a21dc3dd87eb14ea11442aa8d2305e6315c12283ac84e707ec3de83331ee9090e3c28435088220320c3c455034a090c0ad89c51b4501960c38065063228ec18d806d10b501960c3806508360c6418689d10662315c7e181271eea09cc0fd441b9fde061e4d6818714760c740368876830f26b4489818707f219dc34c83e91fd62a821fcc91310d209be6658a9e821f0c6c45840659cea004403285f910d209bc18c8ed1021d0ce66918a4484df26fc4d6855b063615d442d82098d5a0c5416841c983b226a20d3c963130612b44a9406580ca00442fc81a71aee3e5c2568a00834f28344f384ad13e901960328e7482ab0dcc25840658ae2061c1788c5b10d205547428ded063201920c3c0110bf1055640e885a823b0dcc259410f9d422a7a032c87700ca298a04ac8df06362a5200cc20905020d6a008c4d1012a004400c810f023a40241fc411d812a043c27780190022061c2b884d702aa069c08e808f03fa152c29f84a3031a0bd417480f904fa30640378258834f055426b8095021e13bc00c81870ae21a1c08e818d01f2306403786dd04b105560aa84d7021e13bc00881870ae204740fe854b0a7e128c17a81a705d20a2419c4155821e061c34380950ae2004426b84ef0a0a3fb408e81fd0a7e0bd475b811d0afe307c27785531cb238f472d8e4f1cba0d9c0da8059077a010413781c900de054c0aa8c191c5220246e080bf0b6d072671e803504b2096c6f882ff15d60e7c70e86371c51043e00c80111099006600881870ae2072408784ef023a128c17a8018867309f412a41fd83fa3462087c10f0393025422a80110aa6225c1d2410f80221a72055c037103502560088f2c8033346400c817d04fa3e8412a407d84461dc2008c4d1002201f404a84ef16020fe400d805b208102560088187012a0cdc19c81fb07fd025603e84d7015602540088d3d07fe400423c85de81d315240748bba80fb004403e84d7021e0a241a985ff0392061c03e84d7021e0a2419881a78af21acc2ce842a821f069c0c3807d0662043a03ec011034e13bc221807d05520a240e4807d034e106c15485790d661674144842b8a2e10aa221c55306ea1aba20dc1a700fa0aa42778011030e154c2bf868718ae3f0c20d86d30b16052c01e407d8022069c277825519b2096c037841b0ae23dd426b8ca5042e061c221866f031a15cc328807c8887106c08e80f90f4d106e1138fad094204720d3c1a7030e0cc451d41fb998e39ba0d3c0ab0022061c26b81a707fd072626281fb0ffe18442f641a787d6069c330841a815700447ba83fe80fb1ab4486868b125219ac221401189a200440c3845d06620cdc2a9807d06a602ac27782a7023a32742a485430a9614fc25181c920821dac03c8013185a3c7203ec18708ba0cc408783f6802311740088289030e0cc426b87630b9615cc359859d00f9004631c801109ae1b3c3b2410f89de043c12a4639830e117426b83310af21ab434583f709de095410b8eed0ca21cf451f866b1251117631c845d030e333c1fb84ef023a0a9c2a484a3083e01e48204639830e333c008855307ee13bc12a811d0a92150c29f863903911176268845c8c231db427b880e88bb184426b80110eca1b3c144845d0ec51b3e26285750d5a1a2c27787ff03f6095410b866b1e79184626884d70d9e18423bcc56d19091b3e14480110af21acc2ce81870d9e01f422ec4ef0aa6117469146118c220d6a367c5790d5a1a2c1fb8c571b160f8c10b866b1b5d184626b85790d661674356868b0c2213bc12a8217194a194441b831b10862104335883e8c23061c1fb82bd10061944417407d8a2e1cf2008c1870c220cdc19c807d116e03d4203801080fb13440c38611066201f426b86cf05121d8a308c1870ef2114426b8ffb1d7a03d42a085490a9a047430880951a7a329c737847904ea12241ac908a8c2318443bcc4d1030e01f4367828909ae1bec3b1ca3f0e7a273c47746fb857a17ca367c07d09ae1b3c27782550dbb085c40c46cf8eca01f60c3807d116e03d420386cf066e0ce4008c0ed002239ba367c07d01ea) (ReplayFast.packedGroup 6 0x14f400b84ef076a034402782570da23e241e280bd052a0e1c0518ab320e2011413b834f099a048c25e82fd1e71013e00b839d046a3d140a08ee51cfe001c1b19071008a013c1cd8f6d1d8a0d9c1bc8115069e18f426f821e8283005c11a814082bb1b2c17c41419e8a3b940039071008a0b4c17c804f1eda058c05882951d8a137c1de81b9069d034604e801701a23d140a0815d06c23bcc1af415d8afe223a0a0c1731dca001a068c09d002e0e7427782570a463e2414a8345070e0d8c838804500860f04018826b0c6e0be4741821c802f154c03a80d1002e31243018de703b63bbc04e8233099d005e03a845b09de154c0ae8195003e005c5378e8106d615fc0a0419582ba01d4277855307a63a046478fd082bb03446338a6f08b601d42a986291cf6356c038801f028334dc23940d180ea116c2db85cb03c229bc1e280d10346067c82280a319ee08940a0815d032a007c1b58d3681a3172c53781df03c2314462480c501a234da2e5c45b09de154c2c585498a8a14f42a185470a9116de0308a6e8b2b051c7f44567a02e177a2a4c553097216042a7453f8eea0c543dc406986ce0e7c1bc861900d112662ab84991f9d005600a90768a53015c34745278a4e23fa0f1cd9503c50e9e19882bd0ef20e9a293c52715263fdc4d54527930e2a4c509450f90b236fa011c553004514160b0871289cf1e8c5b644798e562f12118c1e50aa6139c23c9015046111e6036823087573d5c23c43a98aa61412191c3a907550a36191828d0f210ad604e82b4851b0a5c146879c8a17142c14b829113a5142e4f8828d16650c8e148828d0fc50ad604882b483eb07d41918b40814302842ca43959a560e52282c4ed1ce507d614b81f48a07159c2be448b8a82122a280c50508de1bac39a44e3879e13320dcc0410371133e3508cf6898b17fc0c644bf895a129c07a4267844e07320dcc1b904ce143a258c4ef03b908162778ca5040a32740498b8e836306c41ae44ad89de128c0ef84b8894f15246088e68894301b411141db88b613b478a41d7953e076425041c983ae072447e41d783ae076c48744a1953e076c47d43ff87fe1dfc0ec878c89273d4c0758bba891715242a6865888cb11944d5830f1485119618c84ce88332a2c7668a72880b2e241b98bb687ff076c815432b96e20caa1edc0bd01460f6c15943e580be016c12b43ad80de138a1d3c3311d6d094e02f8252862b003c0b441618e62406a0a0c3e51d71003e0a08315001e05842028a6e862b0504007845b062a33ac0cf8161074e0a8c6a243a7895609342488194837f12440df43158282003c0b08c5100ea116c2788f8f1e2d09ce61d82db18c505860b083ff02810826061902482c30f74007c065039e050418a800f0f06058429282090ae9058673b855b08322b62007c00f0916058403281cf075a123c1394315874e019206acd9503d1003e255841b08ca0c5406a8235001e0502248c0211e49035603281cf08ca15e4356831505a219dc66584a11ad212cc24884930fda00cc06a80df0e361c6474d44a180ca073c2bc86ad0cee332c139431580ca073c18a446588ca12ac0328141034a11546ca81e9039e106c2bc86ad05a2034c3fe815904a23bbc354848b8ae2050403284ab0836069422a82f1206e092c7a0446580ca073c7688bf1153d05862b887e902c1117635a86010d661674356862117b210a2221cfc510a2056220dc1e500c90abe21d8ad2843f17ec10f4141855e050422b8555044616d444d41419e7a110c20d8a8d14ea21dc76885750d5a1ad4324860115061fdc0a084be88870c6c446848f0ab612ac43a8e7688370abc44d84530afe15c411184f10b1603c43d6841a88570c6c446441b85e231da20cce771ad2156c22087cc875b39dc6b4855b13810abe157831b05320e9e0e78ed111250c565858a9e858b123c54f42af8532073c446855b1cee123c47440ab8156077214cc0651e590a2e1b9841884473fbc7fa421b8862258a0d3cefb034d073625381cc82d705ac23241f984e214020d3c277055d062e01b8fbe830f04d4111415f815e07e208bc15b02be0314807410f8622217206ec31b061a20ca032c18b00ca08d4008810f022e061c0d3800f801e24bc0ec830d09162c442478d6908821f52007c1350696311c00786d70daa260c4c9899501ba11043c540dd8af2320c35986b50b3a1804214851308fe120c27d84f902ce32e2007c1d9001e123c6658e770cfe14a430783150599003e62381d91fb22fbc600875d0eb21d6c68982c5105215e46b48c8301aa037435985250922124c145859d1d32003c28985cd0a05069e4c48c9516fe2f945fb874f0e9a04d411a8c4717f22084220857919061ab435986b505160a64310859d0c02144c23f84f917ae0e341d083a30906059c018821a830f043c0c581870856069c0ec83a716fa2dbc5c2843b16150e9e0ec8273091e332c6b48e770cea156c2e989c118ae085c272876f088236ea139cbef095a2eca0c3c10f031600445f28ba7087615e43568649002220843cf8bd6822f043c0c5833300223d340ec831b11b623a42478d6908821df2087c18b00ca043c08b841b125e043c08b80650316106c0c381d9061a122c3ea848f1a2635a406985c108722c1a08bc18b022e0e9c4974117821e331c0c38065074e254c4b189930f82)) (q (ReplayFast.packedGroup 6 0x4d402d80631c9a392c1b480430062388c02c800119e233cc017904f068637bc31a85c7028a16b470d804d1a9e0304057859101ca390c0e881531c5600e4098402d8062388c0168485090e394403480311c4605c40318e4d004a381c00081030ca630a470d844700f901a60168cf119e601a40188e23005a00942438e0718521eb2016c0311c4605c401681aa80d3122c0128da91c9e00c471181711c0e000401681a9020630847e18eaf1c361ee41ea85e502321f3a02dce4b1c9e109c728842500d200c42428e228063393c0318e4d00b2392402d83bb02ce00c4035805b1c96109c727406b810636dc0128e071c9200cc0318e4d00b60eec0008fe50b463c0433c8e4a80b7018c726805b0772392a02dc06b1ca6016c72381651c9e39440318e4d00b20094703802d1b6e009c056807f04d205fc36f406b80d6392203fc03f1d9e1762035c05b1c8e09c40b28e4f00c6393402c80319b6e00fc0568ecf0061016e7278e5100c639340128e07005a06041e38c651c823924019841306ce36dc01f80ad0062169436285b906ee0e7c6f7805b0ce6394c29481631c361984065833b0d25018e0318ee51bdd018e0128063014601ac70d83c500fe314a035c0a31c46024c72880251c0e04fc72780c102fe01ac2e481091c9101ae2ee806a814736dc0008e4f1c961a6c2d485bd0b4a16e42d18f01012639440128e07051e3924212841306ca19e4744844506f60f0424c40939b6e029c0128e071b6e009c0008fe50b463c047278e490d02392a03fcd931eed01ae0168f19078a009470385d1065a01ac7218ca104ee103a035c163005a3c640358e53000202c40cc8e4f08f639240128e0701820f1400080e708fa17147288f0108e2109472583c10cf101ae0008279050a390c72380b1072d00960128e4a806300ac2ec402580620f740124031805a01fc03c8def1c9e392403f8025000236dc34d85a31e021a04728848502fe4134711806b006101fe724807f1bde053c71181491c36058c012813508f600046db802b015a1e240cc407f80fe3922018ce1b0062009423d800101261a7c34d839d1c9a16a41e285bb0cae388c242832f0d7e15b47e5842c80ff04d403f839d073e3f8c726407f806200040498db6804b33c46798025064601fa049c69b014e1a5a03fc07f026a00941e28001005a0fbc0498def0a4636dc72180c505b5026e18b8418812700941e28092804b00947274093806e0ecc3328092804b36dc72680011c9600946f7802f084a109c2378e50804b393472583b91c9200b46db802b007e016402d8025026a053c0a48e231c3602b42ec812102c6168c728861f078e05fc12e80a2804b00dc01280ee80ff03c4012c0251c9a01a47248367081a10947fd86651bde00c41cf83770c4e3c048278e4a80d300042378b351ca100967f180251c950176375831508f10096727840d000200947118e490c2e0d94201837f1ca20f440bf8470805f044c34d40258c2e100c35f400180fe388c6db8e4f0216381c19780c302e200b400083d7004a00bc02e8143067604aa017c02f1c8601fc7118db702e200041eb802d004a3194720825f090a394423d8e4f0216381c35f8425016e37bc053803f1c3605ac72685070f01009603f8e23019200066798cf1005a01fc71180b71bde36dc0b88e4f0216381c0178e4301a21afc197856d018606ac0d7813502860d2c70d80251c8e2e2c000809b1c8217dc821867b1ca631c471586250249009603f8e231b6e393c0858e07005a05c40d581431c3604d40d7832f016e37bc01280a7066e3c647268e7f1ca201a472440d187d206ac0a8851e805f36dc727810b1c0e01fc7118171005a33c4679802f07d214840d581af0d7a3162017c07f1c4633c401781a700fe388c064c4851b6e393c0858e070d7e2e5c197402f80fe388c6db8e4f0216381c35f832f0ada030c0b880b71bde029c01681ab0d7a04d40a18e471716386c04d8ca10bee390433d802f18e238aa062c235047608fc72082311c5502f607880ed0192107205bc07f1c4636dc727810b0316381a052c6b7037d01fe03f8db680d704fc035409399e233cc2c5406b822a381a016c0a5016e37bc6db8025018a3f940358e530176388c016816702ca39441e58e46805b16a42dd85a51ea2168c11780c51b6e02ec71180b71bde02f472180a501260344703813f005a18bc0cb863f1c5608d41a88e41045606f472382f7056e0cb470d40d18b4a3d440358e531b6e02dc6f780250176388c05e8e43014a024408a8067044218fc11a80d0822b04d409c833f1c3503467158c0d1c8103166db80bb1c4601fe0868e4e80d7393c05e8e4304ca36dc01f80b71bde009402980bb1c4602942ec85a300d639441e181670c3d01ae05280bd016e37bc05d8e231b6e00942ec806b0b4a3d44721809300fe386c09c863f00ce390411a8c0880ff16947a885a3017a390c6db803f016e37bc02980bb1c4601fc57d8e47209a198409a863f05fe390203fc3c11c9501ae2d586050b4a3d443628e4304ca36dc01f86251c5600b4110823f1c0e04d409c829b1c36061406280091b620f0c728404f875201162bf8017073a08d40228eed0a92077c120824704fa41f467d83871e560d8c83882d3068a0a541e080310b6601aa022c5432092005c277804500fe0962022c5830a86) (ReplayFast.packedGroup 6 0x19b434c81950716054c54684550bbe198c7ba846d1cde0a8c279415389062bc428b410980b613545e440898c761f4a02dc4db02123abc02d84d90112400418c8153137a27c4508879d03de037c0e48fb30332181a0a9c10909b2016c757808920020c642a881a302a626ec0dc860b0bc23f7c50741b99d5e400426c831913d6037c4dd80931f65066615d855f095d054e24681d91d6a066433f89b50c1e037c1868153135e2fb44d941a38f1e06643cc4089863226dc0cc89f880b7136c08480191d5e15442bd84d90346400402d8bf90112069e6f38e7b00ea1ac40f5408981120764562855f057607bc0d3408983b2123404487cb157a037c6268cd302a5022641581ef0576157c0ec80df05a2184c16c405b8032068c80084d90af6136c084805b033206f404481b8837b07bc15d855f06420b540de861483732dfc5eb8821174e06e422f85df17ca1e7c32681bd8bc23f7c5fb41b987ea11245fb40899d5e15446f38e7b0d62001a02dceaf15b612ec757848d1d6a19d42e9808907ba2b845678abf00b6048a044c1d9091a3ad433b86991d5e0224289848d1d6a19f42fa84f70f922b1c06f843d082e14bc30641a389b2068a0d3c4c31899068e7578acb02122f140ccc1ef0576157c24684c31d69065e00e80130952102a084c4db0211065600c83530ca205e674e8ee08213042454f41419d5e11540d2865302b104267578109092a2a842638a34821313dc55040cd9d5e081c31d8e9f003a0c9c1af4019803203347578a34819b033400c817881df0c6c41c4019819a00642be854119563abc0778acb09b22b6c246891f1d6a19f42fa810915b2312c563841d08b210aa084c5ff085503be06689b91d5e04241998eaf137215f406684d902121504077853d195634d44c48551028206465f681859bce23c20a0c97112a618c44b140ef819a26e47578109130617fc19940cd89b203344dc898c819b26e47578adf01de033400c89b9028207647d9860b0bae332c5f380cd0282076400c8fb30c16175c66589b9030a064421b8826832326e46558bc6830b38f474e80191c2600ec2be85411a6d05064dc8bf481df03bc26c85ff019a00642be89b91956061433e85f50322050418d8319118e214c1f98309051622ba0c8c5ff019a26e478741858bfe03344dc8f0f0bfe03342be89b9028217fc18d831910a60c2445787c111c1050606689b911b903be6558eaf179903661b99027051503364dc8a98803326e400c8a99019a00644dc882701be2eb2066c01913722a64069857d0a8200644dc8da919561c445dd80ef019a050406c882682832354466877707f604ba077c0190afa034c2a089b9195629e40778b9117760c6c46340ef995626e400c8a7901be202a00cc0cd1d5e26e400c800103de0a1c0a080cd0afa034c2a08185177603bc4b14185819a26e47578109108905060a080cd02f3244c077c1ef13723abc0774141819a26e475780df02121e2a066ceaf146a10ac2be80d31d5e28d42a08bbb1b8a2b1a05ec51b02f202f424d87ab019a15c418c831b061a1e540c8879703be078422c8f531c2e107205ec51b030a02f42288ebd183d02f606680bd032a10e453e80f50a9a0c64186831313aa05044e141958f760c643d0418589fa05e60bc82430a36061421c8828830b074c54f831506320c6c18689fb11920bcc5814179830a146c408848f062a065453e831b061a0c4c4658b0705e605e20cac4390ab21eec40985751cee0fec5c64185830a146c40884510a2212ac2aa83dd09e6348c51d41859022123c28d845107d20bac2ba8e770d5607c41638aa082f31f9c21c8b4482d71184469416394461a2410982111bf5022609580891746058c26a8ad082c72ae41b984b30cfe183c246815301be1f120a9c2cd0a5e1dea095c5510c520492044c12b01122a340078ad7123613540ec8ad10ed215545698ccb0cea174c1868b11188e180c56a8ab909ee048c566412f886e352a066c7fb0021032606680c8818b14d409785810b063bbc0f1824b1e2a05e47cd81e9018a40d20a8c3b51a89053e21883e682930cc462b8fc305e63dd46488229024e0f6a0a2c5df1d5e41a20a0c5df078e0eaa09fc3f519ce40f209cce9d025904c60928a8c82570c4c5564125861a2c42091c4951985018e324865d00c504862018492823313bc2a9857f187a12b425c8d190a96333c17881158a0230b41d38746822707642598cd3059904260f780ef8002006674f801881cf40b428a40e5a08e004206dc3110ef9034622985b4817b114445b803b0179033e62289f306bd032e06583bb0786398a065ce61077a3992064c2dd020103160228c1e816f0cd41af40a38aa61422049c3af131228540ea8a94805b0ffc01640838b1614ec180407f9816305c4488c3a80fb416c80e866680d7036c06c8a2880d3380c706820f1b4d018e1fa838880b72b8c56f84f715c100e654880ff019e107a018c2b103ca27940178031063200e417a8e3280730a4c1488904806300c44ef89e5005e1ebc0f282b105ea38cc14b828d13ae110471e403193be00bc3d781e5056200c417a8e331c7a142c21f828c806307944ef89e514a600bc3d782b105ea38cc71e8297051a267421c8d130fde07d2017c3af14a500b63cc87b103aa1e1a012c5570aea071c1fb40019b6e00947038027005a)))) (q (q (ReplayFast.packedGroup 6 0xc74034831910ed01a611a806d046a28ea033ca73086629ea01bc33718e5007e616801f0076100c0618d36803f00840338c7f004215a47fd85890cf630b48008037016a0964105866900ce08e41cc80b5003d019e01b90010cf60a640108569185a109402d82a9054e01e426e84ad023212c201bcffb0b12400433d8c2d0042096c03c80911de10086201841d0ada100c2288e7d0859005661690010d2a4004616867b006e00840338d1d094613bc00a80ab1aea1bea01bc02100ce34742518403014613bc00a867b185a03d480082fb01f203b425a820509ae00dc00880ab022a007a033c5831ff5005601084031ff6400430b8c2d0b12160c2d88d1d002a07040558fc50df5008601082bf057a01a2010c02105820afc15e80731af603b40338c4880430af415f802100d201ce20184f100e6199c01d81dc80d3100c20e858908b230b406380aa80430084228853080430afc0348021024206b2010c02100d20afc09040698a8e025c034807709de27b436083e480ef0afc7fd858903d20ff2034c099012e151c16085550b8211442c58c1f09d601a40fd80ec80d30b042a3856d08061554052808e80cf0b0415e80fb1d71008607d82e505ba06c200fc299035a0bd400f80011c4a387c6d58e271bd6083c1cf8950803f06240c7401d98ee31e42c540138e662f3a001c4db0006007400984251d5e1f74081401982d6236a001c013084a3abc83480ef003e01dc22884550b061354009842500320fa41eb8bbf06be143475780191d3e03c42bd87ad06be00740108013084a0064757855106961f84034816d0b1e0324081810f026e0e5469e8003021225d411a83930152019c1df80ca803f004c757842509b2007a03bc013084a3abc044406b83b2208200ec013084a3abc04f8013084a11bc00980770f762a3421b806b004210947578101020600744bb809d12f2080c52b406b819e116c22b83dd00ee004c2128eaf20d2004c75780f10f762a3421b842512f2385403580eb025d033e00980770f760f745468437084a2e744bc846f1b1d01de7578013084a01dc04fc45301133114834848880ef004c212807709b23a74757810080ef027c04480770026109423784d9019d03ae21283fb030e1e92067c0210026109475780cf01d6076423c8da700d2084c26a8e9f1c2103ae00984251c06380459a8433086e2e8a067c4250eea01ac3da81d90ac20aec2478ccb063619d43d2859a813f3abc009845b084a227a044c013084a3abc82d407780261094757807c8043244c199878b002601dc21989630846004c212878b00ee135421b8021028a25f2010ceaf0032004c075878b00ee10dc0448355034a050c6578a8d1ea6008416181248113044c75780130f1601dc26a84d9086e055c044809f151a25ec0758d3505760fc42ae81cf11f20c3460e8b10813f004c212814480ef136c03b8013084a3abc081889f019e027c22a8c9a82273abc48f40ef802610947578c4480ef15441c581908027004c02d80ef00ee241c2a88bed025503be009805b01de13644b440ef80b6004c4a389070f1603bc4aa8eaf123225b408982bb06e6037c247855f027e2592089c4d512d503be009805b120e3abc48c82bb00ee136c4ca84d509b225ac4b4855f01de251c4b6848d09ee044c69a412b861a2492089c3f10c562594346812281df004c02d8077120e185c73d831911ed01de009805b01de241a02dc01300ee016c19940fd853e14ac145405b80ee004c02d80fd1d5e05043c58113129625fc06f897307ea0d0426c897a822740044b140fd80b601dc1ee812a80b701dc009878b0aa211ec80080fd0c52248c21e805a81fb136c4ca900109b213543c58113087a25744ad8945091a03f2089c4d909aa1e2c08980df02a626144a78807091e262a0a9c78b1d5e054c48b894d091a25243cf83f51fae191a0a9c0df0b3e2622089c4db09b2400426a895b12ba12344ca894501fb257c270895680ef004c489405b87160612009c4d51d5e03f426c801f1d5e016c07e80130b1e416c0808c45003a081c09b88ca803f3a74080401381fa016c08980191d5e2efc08081030026007c048809f00ee3f441d88b9c822703f402d8eaf021f04040678013168503f607e85651d5e2562054cdf9041e3672033c0a90bb6019c0b185af008241ba084cd9f1c0237dc6f9861d20e503f6084805b02a6044c75780f10aa215941a480fd021e1f540b18179188207bc1164179900a28f2087ceaf01e215442b2834901fa0c343dd8163153207bc08741639b42382c0868df882a7006402d80f1021213647578359064e007474e820702c5044e757805b09b215942a88113201610240cb84a50a9a17ca089c05b09b2042400c80f11d5e044c1a9817902c5044e10581c508ed042602d80d3185a1eb2035c76700d621fc06f885c819b1eec18687d480b7136c26a805b02121364066815317ea3abc80081d9032a1f1c5608abb01be0dcc06cc0d90a5e044a0cad001175a065406f8826832b0aec0ec81131f660dcc30585d71b31054e06685651d5e154426c83dd02a618a41868b1282a707646d78de70a8a0d3435881e500ea07aa066c5651d5e154426a80cd17da28f418781a71349033626a8eaf200229b426c8a8f152e1bcc3dd8a5d019a10f454681418bbe05042368ef0819b136426a80cd1f82) (q (ReplayFast.packedGroup 6 0x15445fd40ef80a603ac2a8805905ea154c077806481eb15442aa83dd036503be049806b81da3142016c1350aa615442aa882d0f761e2c016806503b2075403a87f904e50166029855300b21eec3c5806b199903ae2c3855510ca40da02cc05901d50286050855501e21eb460540a18aaa03c414485530aa203bc0f680f50f761e2c07d853f0eea076405040fb8aa2161c2c280fa81eb155407885870aa2161407a80fb803a03de17182f081eb154c2a885550a7e041c1718cac81df155407885870aa2161407780f508f603dc635801d18fa02b40158fe505ea16a41a583530b7606740b28c7a81ef15543d640f58aaa15443dd80f100a6154c0c68d51190214fc17a8353061a32243ea40ef8aaa03c4029855101de063465d8107190103be2c385530a6e14cc2a88523091205fc0998eea81db161c2aa8c21041101666138cad0b0e15542c2810702ee0074061805881d732b42c38585184e041c548801c813f13146a84085993e154417885870aaa041c636817701ee0162041c107152231b202ec5530aa20172039c635013d014e077808300a614ec07a853300e60ba41ac80fb059e0d2c07684bb084a161c29b85510b0a14e47b78f3504f2138c08180eb010a327c086882d021305440324085865215540148085194631bc67a810d01e2059409a8d86810b06d410781f7010a02b43388cb481d732ec6828d6519be02b413680ea8207154c35b904503c903be07a80ed00a603ec21285870aaa30ec1948c0b01e233ac077407380a6020c198835706a603e421285870aaa01cc0789023022d03d602984250aaa0b8c07c80f5199a31c403940f5839e014c173808305c60d7405c80ed01f609d42a885550b0a134c15983fd1cde14146a840a1905a1e2c2f7801a80a7020c07a80ed0512154c29b80a1001e2fe456d855b00a63e0c27a8f6e80a7020c36c810301da0284007855300a62a5418d88df00ca2c7483280ee80a7154c54a831b11be161c0cf8053192902862c385530aa215542c28aa3176e265c5fd81d90142333474e882d18e2037c00e4103810615445408553001e17e207ac4d301d902862a882f08107020c29182771e8d020e07a8523014203b42a882ef1a86161c29b85350b0a05a46d6808320ca3b5c7b741018a460ad207ac5330a761544350827704ea28c2077c5370a6604cc26640ed8aa6154429184dc81d706d410781f30d75039622a8cea81b70cac27340198032232a06cc31b12f1035603b8bef17d6048c5be40cf80361b32065c42b146903260ef8266818f153415c86db084102de2508a3a80ab0a5c52c401b80aa008400d8579016e10fc2fe40b794ea3ed400dc0c70af215d42ab88ef09a2006c1ee841a803702dc00d868701961c3a05bc3dd0af20194064903f016e0c443f285df08da07ec3de8902819315e42ba855711de134403281a5034201e406480b6819715d42ab857911de032422a81a507ba019426880d48193036c21f83111181031e0b08578816f2bfc21f87d480a3014421440b580a207e2055c051092d02a60288afa801b014400640a580a23ca2051c0510b19027e02885c2813b0144155409980a23eea04bc0510b2502460288ed280e701cc6a84081879e0202047c37303b20362044cb5f1b862cda022c4ef008a0dd203cc1391f8501de541807900ee2f8203cca831f563d3c586807917ae02245cc84ef0aa615fc5ee86af17aa10ec2bc86b30b3a135c5ef813b09a22f6a044c07917ae1d0c26884bf003e2f6c5ea8bb908ce1acc2ce84d717be04ec5ee4079853a3e4400780790d5a15e42ba827f0e0610ec0108b9880f319dc6658bdc80ef000c7c84071802201c427f80e480e70ca463b4059a04a03c202bc3c702f5014e04e8335024e02dc0ac815b1d4a325c182405180f201dc02885750dee01dc2ad86fd061a01dc2ab875500a215e402b870d0afe0af402986c30e9e10fc0e5872e80af02f403b4055817a15e2029c6d70eb6076404440518e2e1ab43458051014a1d2c356865d00ee015402c807300ae0264029800f011e1cda029c05900a6315c7e183310d4e14740f28e9d06be04f40b78c5f0b2a04b202bc6ad0cba1a2c03b8057012e003a02bc05500ae1cdc04887491ec61c74738852b0c9d025e03981cf0d1619dc58b826f012e0c642bf8fc30dc23a7481f862d064901ce345865d00e6027c04840998cba015402c809901520c3405140a98cba1bfc186809880e701dc02a80590afe01cc58b873b00ca280c32a872880e715fc03b805500b21cdc50187270caa01cc14c40a58d5a1a2c26b805900ae1d5c27284951d1d028e50187008133015402c809880a31c5c02886ad014a01dc007874901461ab40528a9f0d5a188402c805307461b1c00b8720814b1a2c02c805709ca14ac32e805500b2113c3a040a38dce0c6437b40998dda280c37740518d5a1a2c38b8051162e0b5c356868b0e2e014458b865d00aa0164370809901461cec501872905e6007c364874481471ab4028868b013f2c5c04b40998e2e1ab4028868b162e1bd2028c6ad0e9e1d6c32e807700a2015402c8057124e1d5437b830d06321c34373857f057a315c113856b094e1cbc50187408113332c61c8b1680ef01dc04440979f021c22048c705061a1bc2047ca030e4d022638b807986261bda03bc0030ebd01ce2f486a880d3) (ReplayFast.packedGroup 6 0x34e41318029015e00fc00485111b22134c05a8d6d097a00ac68280a5194a002c00e402f8a7214cc216800907b20f7c1f483ed005e00c4269803b1b1a0b8402e403b8aaa154c2a8805301361c8c06d802d06e62e8c186803b086a10bc19d868505dd00ee2a8855517923f645c940318a7214cc2168009005e00a46b683e9004e15442aa833d005a34c41088cd51f6233e2017c0091aaa00bc0188cad07d2354423e8d511aaa14cc29c8d49085a109c84a4031801200bc0b880bb07d206ba017c3d907d2009c1b080bb06b605f42c385330aaa14e40d58ceb006e10b44cd40299876009c61180090aa215542c28029084a0ca460580c3204631c4603825b182e08fc1f486e4805315442aa83e90319007601382448017009c2a9858503760072004c00b0a66154429c8009078e0f5c2168029017a1bac0168ce08053019c00483c70a6614e41e283d7085a0f2404680af0aa215542a9800b19be02846bc8d851b22363401482130e220d1c3b6852d12f211e484c814e8013002c2a985510012337c05084dc8013019c004800b004e01ac02c802f007600c402185a3009233246498cc08093009c0398ced041e0132021c0270b0a09547808f130086017c2a88555042602bc0399097009216ac67c8ce90c0a3a24340823703ce10946848215090a02f45054043804e33246608cc5042235c201dc0430b463c04789804b004e00ec02fcd3319da34c41b2820f011500ee1099097009233e41b2906d1d121a041c08d01084a34241e0806100763432017c00b0012019c0358059005e017c0e18ef50062010c2d18f01195a02b40868d491a8e1cfc7448681078210946aa803b1ab1010e01385d9195201cc64f403181763442017c281004e161412a802f0b46010c2ec80270b0e154c2a8858500e632a40b98527021200c2039c213098100be013858504aa0a04780804b005e345c68d8e890d020d9483684251a4a0e0468f81810782018473780811a51012e66b8cd506ca41b474486810702336c2128ce10782018401d8ce4805f3c0401f8027036e00bc6998d3106ca3a240518425017e0b9c082402f8aa6084c057825f046e012c2d5860505360d2c017406b897601aa033c5510aa6019c25d84dc80cf30cc617800b182e30ec0138c230012154c29b85330aa2019c60d8eeb050a01cc106863280e73a2483686810c3630dc61f83eb03023c62033c00b182e002401385530aa2161403983dd184e08f416f825500ce0bba039c009001601fc7e28c268093009c699909719f9002603584bb0016009c2a885550012332460b8cd719a2337c057803f04c6016466a8365001a338402185a31e0241b4744838119b610941e08ce509923304108833d07ba405a021c027199215446498cc101ee3332006c16d077e01cc340400980d612ec01385330a7202840248c23185630cc0218c2f06ca00341068c1b0992310c1e083811e62002461f842d02da00b423d8468801b0124617806b1866009c61180a10976154c2aa800d1836425c2f586350d023a2461f861b07ba12141af8c130f260222006cc33185e0d940218c2b097614cc29c84c918860f041c08f31001230fc216842712e100260138c2300160f1c041800d0012304c603848502ea263c03f8201065d020e0b28e7f1825012603584bb004e154c01480831a66357c10980af04c6012c2d185ab1e26181484b8cfd099236040af80851a3635f402f827b00920d7c65a8643005d020e014803f00d6028425d8027010635746988263042602bc02585a31e023c4c04f8d6f212e33e42648d7307820e14054861b090a32ca04fc16d013d020e01484bb004e0d9405380b9041e34b467684c91a7e0f041c086350b5a176465480eb0106062c63a8891065212142138d3a81d70f04013873f021631d4061811a817300a425d8027009a168c7808f130702022c1e08ced099234fa026c0270096176402680831952042c0c58c74814f0d9401484bb0aa2155410980af0096168c78083830436265a050c4bb004e30ec69c8d790052084c0578d6d00960d942d18f011e260e041e08d9109923414045c1b50115027e1df80a4811b009c2a88d391a7602f4375408582da0f0c0524083804e02bc0538c5480d7154c2a884dc80b301646178035182d00ee14281811cde020200ec91103c9002e2a885530016137474e80270a720bd4770835f02e203fc73f8f348017351c01385530a6e14cc2a88555092234b4613802b09ba12ec6a48d5100160004266821119262bcc2d183b91e0235347448425067a0f741e6400b804e34b405785870b0a002c01d8d59003a0f04085873e80cf106c2934059805600a466a40278db2009a01dc03b0119014e43687a8805b154c2a8855501360cf430d81d910da2f0a013c5870aaa1614013802d01e2014c1ac87ad0039014e05c8101035100b6013802d00a622fc2a882f50aaa35442d384750b0e161408586bf003900b602985510aaa0d6404f4027814203ac09a80530aa2016417a834b06a600b464f8c1719a205940338d87004e03b46364067993e0214041402d81421544075805905ea014c2aa802d01de01ac07a80fb0206019a035c0a10aa203ac02c82f50aa603bc2938053005a01ac2a8805301f615540818a7314f629841628598820715442aa81d912c225bc4a880df07e60d044c840fb8aa6))) (q (q (ReplayFast.packedGroup 6 0x3f0c02c8111174e321c0228b7e806b00242fc403380be2f12007c0090066165c0198009001e00a44d14033801e115402180490012106c529400f826a00240078235006a0bdc01c8049008205a41a5805700ee2b6c3a68bf716fe2e9c2ad843b07ea15dc35686490cba1fdc7cf8cbf190e0304019836f08c6047c2e885d5012e0c7c24e8cb08083003c01a8049008201860049030808313ac01d806521123f0a01cc00917c900d60048c98801f002440a400b9cea00e401a84d7132a08d4007896312261b5421d831b066615e400b86b30d6a254c189859d0c02002c22e4039801e007c01c896d14ce01da01cc03509ae2654268801f017a15e4359859d0276263201ac0091311003e1438845001226244c1800f09ae33746638029003a23c2007c91306360c644808169108a00a44c14009862a006c35686770012003c14c81cf19963cec137400f862a006c35a86010d5a197433b803500c201dc201840707e2010422c8069001e332c13782d10626034c45b8067007209241288c5708e5003e00481cf00ca010400781cf04a60a2418a868700d213ac00d86b30b3a145c185400f80c2153401a81cf008201a4275831500361ab4345865d00ee0fc400784ab0ae2018c7d4848f1ce2193c0888217060e0eb426e81cd1cd101a603085450d5200d201cc0bd0071019e0308035080602f422c831500361ad430086ad0cba19dc03b83f1199609bc168831301a622dc0318039968a2d4c230803880c30c5401a800900c234d414c4061839e006c3568677006a332c030826f05a2317476e406180361ab433b8035001201940e78061177609bc06982d080c3006c3568677001201940e78ccb008212ac51f8fc3207e05bc03c400f80c2019c00740618012168202bc0050c5900d618a8009006a01a402b8d0300c1015e00d86ad0cee0a7c292805680d300d400d86ad0c9219dc03380fd06e60a7c08e8525059628b2033c00900ca002400d86ad0cee073c6658b8480c700240324061806a00245938b090fcd015e00d86ad06e605545164035806a00245b7403580ee2bd415e82f700361ab4345865d0cee010411a80570e5a2ecc2478d15071a193c01a8371042e0a9418384011ffd015e00d86ad0cee332c5d940098082015c0258009062a006c356804100ae0c34345867706fa2c7a02bc009062a006c356806105a2076400c80570082114c278803b01b9018600c87ac80af1eb4004831500361ab416881d90e72002418a801b0d5a0b440ec8dcb062a006c35686490fee01da022c43b00c5002618a801b0d5a19dc13781cf0d162a7c020848f055a13c443b804508a60c44004404580362a7c02086ad0cee09bc0e7868b091e0ab4546801914ea006c356864900ee1eb43fb4041808a0b5c02283a50082003c00d86ad0956106c54f81d7061a0b444e58f63009a0382022c3a5001e006c3568677008901061d2800f00361ab433b8041008b0ebc6654041874a01040078a9f0dc60c341f1801d139501061d2800f00361ab418c867707f100de2f880d4800b00dc2c0800504aa3edc12d806f049a08d41a582d3043a0d3c020826118d201140ae835f1eb23b1c0cd8090808b0d2c1aa80b3000e086462990171eba0e3c1db8090800b00dc00280870089001603a80611db601dc7728004808b160c2c0857f03ba3bbc0ad4037843a00dc00380450b060d6412580c502b501167f185830afe006403a869119ed00de2c18355088500a6014801708aa307c26b8003006e13440088761008900de0148cc7097e115460f81a5206e092c02b40298052000c7ba8f41198e0fac1eb803705e1015e7a08f75034a0be436582d31d8e0f2c2ef40298052015c2ef8061a02e127a02bc2a3054e331c0d284550056093c0ad80570bbd01762128b9b15b61d345bf855b00ba15cc35686b30d6a192432e859d0c02144c28b847f09061c9427c84fb08be059c05885e7013202745d38f0d0b7e11ac754832d190d0176220882080b32a5402e802100b23abc7e3405f80ee11e4841405d80ba3abc2f1405d80422f9402ccbfb178a02f42ac84791d31014e27782bd03be089c8028c5703f9002e23f85130a2e0f0c132800a8013002419c404d80122fb2025c0090c05012600484e8808700247f4403f8012153a00cc0190cf601f201cc44b182a1202018c0090c51006633d803f0032185c2a68c21007205f4181869c803300fc1ee867b1d5e010c83c801900da01dc0f2846f006220b429386eb1b6a38fc08686bf1c4100c60988a67006100660f2850f012611bc00c80bd1c7d010e3fd800907c20f4473c803709da00fc22b8ebf1fa2162a01fc457083a151435c40319f4e00c201dc0091a4500c603489a0805f037c016c2831b1100ae004858a8033036400c400b88fe120c0058167012100a60048455034a13c40068de700ea31245358eef03d20772013cfb301be10ec22e401d866201b46128f751b2e0af462b8fc310021b4c094814901e5003600480d08017064c241400980120fa473e800907be0fa401480270aa614cc2a885550a7210b4017801d00a6036c269833d005a00ac0058d311a660dcc2138b94801700fc0578211001633f467c8cf504c60032005c027194a002c7178cd519a2003466b402b804e34ec67082111a123294005401d801214646c68d79077e00bc6b2816d004e) (ReplayFast.packedGroup 6 0xc06f80048007002c002800b0026003c21e808f062600dc001801d001a00c2007c1d91e9219f433f85f50c1e360a005c0130016001c54a400b802a003c005800900522a8454c8d610cee1a644ed9032801f000453a837314c6005c025800280030044007800319120b84000401180220002002c31300550006012801f00260004002803520c5000600081ef000a28d41898022804b00cc012401f95320c4c00f40058a060012001c003153900de00189e0806b32ac00240338ac60012018c003164d00be0018b36805b000c592402b80061f9a014c00314b1009e00187de804b15f4002402380062ada010c00316bd007e0018b60803b000c5ab401b80062bba00cc0031f69005e0018f2c802b000c1d2401380063372008c2ed0007000c002400b89b60012004c4d50009001e26c8005800e002c0048005061a006a004c0090065003e007801f200200ba007c03f00420bb42d84009863200ac002c005005200ea002c077002a00c400e8017000a0024247838d0046009c7e18011000e0aec009801f001e00d41fa83a10c82188c32590571cd5004e021801900261a9200ac077022200c400e8017000a00241c68039002a007c007850512cd005600a8043003210dc22640238626001a00bc03b00ee15fc60f803709ae15fc00b8fc306620af43438041054205340a58147191240fc01e8022802f135c0048017003a00940168683002100de268803680870054230801880830324029403f884a016a01dc0070626009a005c31b001500160028bfa807300144164013800a004a01bc00517fd00d6002840480670014232402f800a143a016c005132d00ae0028a20804f00145b34025800a301200ec0051711006e0028b22803300145e74015800a2fca008c00515c9003e0028bb6801700144764009800a300a003caa3000b0024268800909ae01dc0028009001e002c0388007002204c422c801906da02dc0ef801503fe060c3228f52803301dc0028009001e001c00d86ad002204c432e81111f4a0056020830d06322c1c00a802513910046004800f001611640038a3900d9002e44d8005199e0072002c00f003a00240058571003200440e780350072135c00f802b0ade033c3568609000a0c6c47488e5008623aa002c00508b2031c65784ad01d2129c01f400f806a009c0078a17001e00b40138009002e1042007c02d004e00cc004800b001e135c00b873d008628fa007d01309ae00bc50e800f143d00be017830f163d00be809800f061e2c82016c027000e00741a5800909ae033c35686b50c021acc2ce8011039e00ac1868b1115ea10ec18d802f006e00ec383802c806f1c2c01b403b8d66167409d804915ed00de06786b50c021acc2ce802d006e014454d403782762c82016c051163100ae01b80ce804f00ac0048045002e00440e7800709ae033c3568609007600cc00e800b008e2a7c0138fb3055e00b2013c007003a00cc01d80090056135c02280170022073c00580471802001c00e834b006600ec004802b09ae033c0228135002e00440e7800b008e2a7c013901305921ab402786a301ae038c06f8bef019e1ab4324801d069610ec20a80490e3e02aa024c75908b9009e356860915ba2ff45c08be70ea2009a023c0cf0d66178435690130696011c5508049087600bc6c482c9009e359c412404f87ea01da024cbe911ea1fcc56a4047808e2fac2e78ad8808f04d406786b30b3a04ec21d80cf0d6a1804359859d0d5a2a643a9802f00a1011600484d70066002c79e8f7b0722010e2e780ca805700cc003800b00da00ac8098daf07c6362c007c00f102d00ee06786b30b3a178401980090016135c3b68ac70a262ebc3f98baa8067007401d8fc300663dda01dc89b0067001c015801d001200ec05b8033002e00440e780cd09a2006c3568af5005e010600d80378d6616745508a9f205a144a019c01b0d5a1a2c32e857f00da0af462b8fc31f3a005c2688077044e0444094801103c2008c01980368077001c0b04039800e02da01ac4d1001100ce7d28b751795007600e802b89ae002200ec0070012002c00e87d71e5a13bc0158047153900ae0b4801b0d6616740158a9f09a20154073402b802e0c4c09a84d1166e01dc0b4801b0d6a1804359859d0d5a1a2c3248571006e38d438a879f00a100764268007803a001c229800909da00ec51d401d800e013c00440078012135c0058007003a00ac5508a3509962a7a015c00909ae05a4014800b063623ac474888d0b9e3e1a00ec009000e01dc26b800b00361ab4345801d09a200ac0198aa1153e32f454c403380ee006c356868b0cba0c34189803316ca300442f8b21134e39c2019c31b006600a45b08cbd16c500ce4748cbd11c900ae00d86ad0d162e145c38a6317060c344e7866b15f20a5c10b8c57164d00760048011000e07840ef801d1e5a333c44d401d8012005401480e5153a15fc15e80f90045001e00484d70446001c01986e9074a007451d400784461154004801102d206946ca8567096e00ec015800703d63b0c03d4033861e0c6400484d704460e94663801d1489003e27b879a8013003c0048094801f0184007800917ee2fe454a803500522f9403b803915b64204356865d0066011400c8ba6806700245f28b7f00ba00ca01cc00900522f9403b8bf700361ab4186865d162a)) (q (ReplayFast.packedGroup 1 0x4001830d0012006c026839080030084000802f0006002c0048013005a023c06f802680070014003800300410016189800a8007000400580190016) (ReplayFast.packedGroup 0 0x1c00583130016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26517 : (runProg 6 (evenMask 217) (s26517,get4 s26517 0) p26517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h75 h76 h84 h90 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s26517 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4866 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5284 u63 63) u127 127),Z961,Z961⟩,⟨(R u57 Z2102 57),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3547,(R Z7091 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z304 7),Z4957,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z5395 u90 90) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6154 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3784⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R Z1495 u94 94),Z5552,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2850 u63 63),Z6426,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4391 u109 109)⟩,⟨⟨(R u71 Z751 71),(R Z5176 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),(R Z5743 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z3197 126),(R Z6650 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R (R Z5312 u63 63) u127 127),Z1047,Z1047⟩,⟨(R Z2187 u98 98),(R Z5984 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3610,Z7408,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z332 71),Z4984,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1207,Z1207⟩,⟨(R u121 Z2541 121),Z6296,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨Z621,(R Z5102 u84 84),Z621,Z621⟩,⟨Z1553,(R (R Z5585 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u104 Z2920 104),Z6472,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4539 u117 117)⟩,⟨⟨Z794,(R Z5199 u90 90),Z794,Z794⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5772,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3339,(R Z6735 u68 68),Z3339,Z3339⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4917 u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5337 u90 90),Z1103,Z1103⟩,⟨Z2261,(R Z6020 u68 68),Z2261,Z2261⟩,⟨Z3674,(R Z7568 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5020 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2635 u52 52),Z6350,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u30 Z664 30),(R Z5124 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1601 u127 127),Z5622,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2956 121),Z6532,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5222,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3388,(R (R (R Z6844 u28 28) u68 68) u108 108),Z3388,Z3388⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4939 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5371 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2402,Z6080,Z2402,Z2402⟩,⟨Z3738,(R Z7820 u99 99),Z3738,Z3738⟩⟩,⟨⟨Z459,(R Z5047 u117 117),Z459,Z459⟩,⟨(R u75 Z1373 75),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6390,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4239 u117 117)⟩,⟨⟨Z705,(R Z5155 u84 84),Z705,Z705⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5646 u63 63) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z3034 57),(R Z6576 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z909,(R (R Z5246 u63 63) u127 127),Z909,Z909⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3498,Z6918,Z3498,Z3498⟩,(R (R Z4834 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4870 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2123 121),(R Z5956 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3564,Z7098,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z315 7),(R Z4962 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5400 u90 90),Z1182,Z1182⟩,⟨(R (R Z2503 u108 108) u128 128),Z6244,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3801⟩,⟨⟨Z559,(R (R Z5081 u84 84) u90 90),Z559,Z559⟩,⟨Z1499,(R Z5561 u109 109),Z1499,Z1499⟩,⟨(R Z2874 u117 117),Z6438,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4407 u117 117)⟩,⟨⟨Z770,(R (R (R Z5182 u63 63) u84 84) u127 127),Z770,Z770⟩,⟨Z1871,(R (R Z5752 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u126 Z3207 126),Z6664,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1060,(R Z5317 u90 90),Z1060,Z1060⟩,⟨(R Z2212 u11 11),(R (R Z5992 u28 28) u68 68),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3633,(R (R Z7449 u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z336 7),Z4988,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,Z5433,Z1223,Z1223⟩,⟨(R Z2556 u117 117),Z6306,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3854⟩,⟨⟨Z631,(R Z5110 u84 84),Z631,Z631⟩,⟨(R Z1575 u63 63),Z5608,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u57 Z2941 57),Z6490,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4575 u117 117)⟩,⟨⟨(R Z805 u76 76),(R Z5205 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1952 104),(R Z5779 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3355,(R Z6764 u68 68),Z3355,Z3355⟩,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4922,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1109,(R Z5342 u90 90),Z1109,Z1109⟩,⟨(R (R Z2316 u46 46) u61 61),Z6032,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3708,(R (R Z7589 u28 28) u98 98),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z422 65),(R Z5025 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1294 30),Z5476,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u116 Z2646 116),Z6358,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4123 u84 84)⟩,⟨⟨Z683,(R (R Z5140 u84 84) u109 109),Z683,Z683⟩,⟨(R Z1605 u127 127),(R (R Z5628 u109 109) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2961 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4679 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5230,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5810 u63 63) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3415,Z6887,Z3415,Z3415⟩,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨Z269,(R (R Z4944 u90 90) u109 109),Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5375 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2426 u63 63),Z6108,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3757⟩,⟨⟨Z473,(R (R (R Z5053 u63 63) u117 117) u127 127),Z473,Z473⟩,⟨Z1389,Z5511,Z1389,Z1389⟩,⟨(R u126 Z2812 126),Z6402,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z5159 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5708,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z3058 121),Z6592,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4737 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5270,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5844,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3505,Z6933,Z3505,Z3505⟩,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5300,Z976,Z976⟩,⟨Z2145,(R Z5968 u68 68),Z2145,Z2145⟩,⟨Z3572,Z7125,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z320 71),Z4969,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,(R Z5405 u90 90),Z1195,Z1195⟩,⟨(R u57 Z2515 57),Z6260,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3808⟩,⟨⟨Z599,(R (R Z5086 u84 84) u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5571 u63 63) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2878,Z6452,Z2878,Z2878⟩,(R Z4453 u117 117)⟩,⟨⟨Z775,(R (R Z5188 u84 84) u117 117),Z775,Z775⟩,⟨Z1893,Z5756,Z1893,Z1893⟩,⟨Z3319,(R Z6698 u108 108),Z3319,Z3319⟩,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4905 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R (R Z5323 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2245,(R (R Z6000 u68 68) u98 98),Z2245,Z2245⟩,⟨Z3647,Z7503,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5011 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1230 u84 84),Z5438,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6316,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R Z650 u109 109),(R Z5116 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1580,(R Z5613 u117 117),Z1580,Z1580⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6502 u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4596⟩,⟨⟨(R Z810 u76 76),Z5209,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1965 104),(R Z5784 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3373,(R Z6800 u68 68),Z3373,Z3373⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,Z4931,Z194,Z194⟩,⟨Z1121,(R Z5347 u90 90),Z1121,Z1121⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3716,(R Z7594 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z431 65),(R Z5033 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,Z5489,Z1352,Z1352⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6366,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R Z4171 u84 84)⟩,⟨⟨Z691,(R Z5146 u84 84),Z691,Z691⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6554 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4693 u117 117)⟩,⟨⟨Z866,(R (R Z5234 u63 63) u127 127),Z866,Z866⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5818 u109 109),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3445,(R Z6891 u28 28),Z3445,Z3445⟩,(R Z4817 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z4948 u90 90) u117 117),Z291,Z291⟩,⟨(R u7 Z1149 7),(R Z5379 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2449 u109 109),Z6120,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3762⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5059 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5517 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2818 126),(R Z6410 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1718,Z5718,Z1718,Z1718⟩,⟨Z3071,(R Z6620 u98 98),Z3071,Z3071⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨Z935,Z5274,Z935,Z935⟩,⟨Z2083,(R (R Z5851 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3515,(R (R Z6997 u28 28) u108 108),Z3515,Z3515⟩,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4885 u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5307 u117 117),Z1032,Z1032⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5976 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3603,Z7294,Z3603,Z3603⟩⟩,⟨⟨(R u71 Z325 71),Z4976,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1201,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1201,Z1201⟩,⟨(R u57 Z2522 57),(R Z6280 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3827⟩,⟨⟨Z609,(R Z5093 u84 84),Z609,Z609⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5578,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z6464 u98 98),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4513⟩,⟨⟨Z780,(R Z5193 u90 90),Z780,Z780⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3326,(R Z6716 u68 68),Z3326,Z3326⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4912 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),(R Z5330 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2252,(R Z6008 u68 68),Z2252,Z2252⟩,⟨Z3663,(R Z7518 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z368 71),Z5016,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5457,Z1235,Z1235⟩,⟨(R Z2611 u98 98),Z6328,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3866⟩,⟨⟨Z654,(R Z5120 u84 84),Z654,Z654⟩,⟨Z1585,Z5618,Z1585,Z1585⟩,⟨(R u121 Z2952 121),(R Z6518 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4632 u109 109)⟩,⟨⟨(R u1 Z823 1),Z5215,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3382,(R (R Z6814 u68 68) u108 108),Z3382,Z3382⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4935,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2393 126),(R Z6064 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3729,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3729,Z3729⟩⟩,⟨⟨Z452,Z5040,Z452,Z452⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5493 u63 63) u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6376 u99 99),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z701 u94 94),(R Z5150 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1649,Z5638,Z1649,Z1649⟩,⟨(R u57 Z3021 57),(R Z6566 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4717 u63 63) u117 117) u127 127)⟩,⟨⟨Z879,Z5241,Z879,Z879⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5828 u109 109) u117 117),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3469,Z6895,Z3469,Z3469⟩,(R Z4829 u76 76)⟩⟩,⟨⟨⟨Z295,Z4952,Z295,Z295⟩,⟨(R u71 Z1165 71),(R Z5385 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6132 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3778⟩,⟨⟨(R u75 Z535 75),(R Z5066 u84 84),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u30 Z1450 30),(R (R Z5541 u63 63) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2828,(R Z6418 u98 98),Z2828,Z2828⟩,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u36 36),(R (R Z5728 u109 109) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6638 u99 99) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z942,Z5279,Z942,Z942⟩,⟨(R u57 Z2093 57),(R (R Z5861 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3522,Z7069,Z3522,Z3522⟩,(R Z4862 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5287 u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3548,Z7092,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z305 7),(R Z4958 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6168,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3786⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R Z5074 u84 84) u90 90),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R Z1496 u94 94),(R Z5555 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2851 u63 63),Z6428,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4392 u109 109)⟩,⟨⟨Z758,(R (R (R Z5177 u63 63) u84 84) u127 127),Z758,Z758⟩,⟨(R Z1789 u36 36),(R (R Z5746 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z3198 126),(R Z6652 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4894 u76 76) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,(R Z5313 u90 90),Z1049,Z1049⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5986 u68 68),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3613,(R Z7413 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4985,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1210,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2542 121),Z6298,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨Z623,(R Z5105 u84 84),Z623,Z623⟩,⟨Z1554,(R (R Z5586 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z6480 u108 108),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,Z4556⟩,⟨⟨Z798,(R Z5202 u90 90),Z798,Z798⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5773 u63 63) u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3351,(R Z6737 u68 68),Z3351,Z3351⟩,(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4918 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5338 u90 90),Z1105,Z1105⟩,⟨(R Z2264 u36 36),(R Z6026 u68 68),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3675,(R Z7578 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5021 u109 109),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1279 121),(R Z5469 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u116 Z2640 116),Z6352,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩,⟨⟨Z679,(R (R (R Z5126 u63 63) u84 84) u127 127),Z679,Z679⟩,⟨(R Z1602 u127 127),Z5623,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2958 121),(R Z6534 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u65 Z849 65),Z5226,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),Z5805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3390,(R (R Z6878 u68 68) u108 108),Z3390,Z3390⟩,(R (R Z4805 u76 76) u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4941 u90 90),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2405,(R Z6086 u108 108),Z2405,Z2405⟩,⟨Z3739,(R Z7822 u99 99),Z3739,Z3739⟩⟩,⟨⟨Z460,Z5048,Z460,Z460⟩,⟨(R u75 Z1375 75),(R (R Z5507 u63 63) u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6392,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1659,Z1659⟩,⟨(R u121 Z3046 121),Z6580,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5265,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2070 104),Z5841,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3500,Z6919,Z3500,Z3500⟩,(R Z4835 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4871 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),Z5296,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 Z2125 121),(R Z5958 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3568,(R Z7103 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z316 7),Z4963,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1189,(R Z5401 u90 90),Z1189,Z1189⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,Z3803⟩,⟨⟨Z561,(R (R Z5083 u84 84) u90 90),Z561,Z561⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5562 u109 109) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6440,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4409⟩,⟨⟨Z771,(R (R Z5183 u84 84) u117 117),Z771,Z771⟩,⟨Z1876,(R Z5753 u109 109),Z1876,Z1876⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6672,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R (R Z5319 u90 90) u109 109),Z1070,Z1070⟩,⟨(R u75 Z2234 75),(R Z5994 u68 68),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z337 7),Z4989,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,Z5434,Z1224,Z1224⟩,⟨Z2560,Z6308,Z2560,Z2560⟩,Z3858⟩,⟨⟨Z646,(R (R Z5111 u84 84) u117 117),Z646,Z646⟩,⟨(R Z1577 u63 63),Z5610,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4584⟩,⟨⟨(R Z806 u76 76),(R Z5206 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1953 104),Z5780,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3357,(R (R Z6783 u28 28) u68 68),Z3357,Z3357⟩,(R (R Z4790 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4923,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1114,(R Z5343 u90 90),Z1114,Z1114⟩,⟨(R (R Z2318 u46 46) u61 61),Z6040,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3710,(R (R Z7590 u28 28) u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5028 u63 63) u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u30 Z1305 30),(R (R Z5480 u63 63) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u116 Z2648 116),Z6360,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4137 u84 84)⟩,⟨⟨Z685,(R Z5141 u84 84),Z685,Z685⟩,⟨Z1606,(R Z5629 u109 109),Z1606,Z1606⟩,⟨(R u121 Z2962 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4683⟩,⟨⟨(R u65 Z856 65),(R Z5231 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3437,Z6888,Z3437,Z3437⟩,(R Z4810 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z4945 u90 90),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5376 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2427 u63 63),Z6110,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3758⟩,⟨⟨Z484,(R (R Z5055 u63 63) u127 127),Z484,Z484⟩,⟨Z1427,(R Z5513 u109 109),Z1427,Z1427⟩,⟨(R u126 Z2813 126),Z6404,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4260 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5160 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5710,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z3059 121),Z6600,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4738 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5271,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5846 u63 63) u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3506,(R Z6936 u28 28),Z3506,Z3506⟩,(R Z4852 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5301,Z982,Z982⟩,⟨Z2151,(R Z5970 u68 68),Z2151,Z2151⟩,⟨Z3574,(R (R Z7133 u28 28) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z321 71),Z4970,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R Z5406 u90 90),Z1197,Z1197⟩,⟨(R u57 Z2516 57),(R Z6264 u98 98),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3823⟩,⟨⟨Z603,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z603,Z603⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5572,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6456 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4455 u117 117)⟩,⟨⟨Z776,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z776,Z776⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨Z3321,Z6708,Z3321,Z3321⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4907 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),(R Z5324 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2246,(R (R Z6002 u68 68) u99 99),Z2246,Z2246⟩,⟨Z3649,(R Z7512 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z362 71),Z5012,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),(R Z5439 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6318 u98 98),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R Z651 u109 109),(R Z5117 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1581,Z5614,Z1581,Z1581⟩,⟨(R u121 Z2949 121),(R Z6506 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4607 u117 117)⟩,⟨⟨Z811,Z5211,Z811,Z811⟩,⟨(R u104 Z1966 104),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3375,(R (R Z6802 u68 68) u108 108),Z3375,Z3375⟩,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4932,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5348 u90 90) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 Z2388 126),Z6056,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3719,(R Z7596 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z440,(R (R (R Z5035 u63 63) u109 109) u127 127),Z440,Z440⟩,⟨Z1359,(R Z5490 u117 117),Z1359,Z1359⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6368,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z693,(R (R (R Z5147 u63 63) u84 84) u127 127),Z693,Z693⟩,⟨Z1637,(R Z5634 u117 117),Z1637,Z1637⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6556 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4705 u63 63) u127 127)⟩,⟨⟨Z873,Z5237,Z873,Z873⟩,⟨(R u104 Z2058 104),(R (R Z5819 u109 109) u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3446,Z6892,Z3446,Z3446⟩,(R Z4819 u76 76)⟩⟩,⟨⟨⟨Z292,(R Z4949 u90 90),Z292,Z292⟩,⟨(R u71 Z1158 71),(R Z5380 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6124,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3763⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5060 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5518,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2821 u117 117),(R Z6412 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4296 u90 90)⟩,⟨⟨(R u71 Z739 71),(R (R Z5165 u84 84) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6626 u98 98),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4744 u76 76)⟩,⟨⟨Z938,Z5275,Z938,Z938⟩,⟨(R u57 Z2086 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3517,Z7054,Z3517,Z3517⟩,(R Z4859 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4886 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,(R Z5308 u117 117),Z1034,Z1034⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5978 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3606,(R Z7322 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4978 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R (R Z5412 u90 90) u117 117),Z1203,Z1203⟩,⟨(R u57 Z2524 57),Z6284,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3828⟩,⟨⟨Z615,(R Z5095 u84 84),Z615,Z615⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5580 u63 63) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2911 116),(R Z6466 u99 99),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4515⟩,⟨⟨Z782,(R Z5194 u90 90),Z782,Z782⟩,⟨(R (R Z1923 u109 109) u117 117),Z5768,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3327,(R Z6732 u68 68),Z3327,Z3327⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4914 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5334 u90 90),Z1079,Z1079⟩,⟨Z2254,(R (R Z6014 u68 68) u108 108),Z2254,Z2254⟩,⟨Z3666,(R (R Z7523 u28 28) u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5017 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1239 57),Z5459,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2613,(R Z6334 u108 108),Z2613,Z2613⟩,Z3868⟩,⟨⟨Z657,(R Z5121 u84 84),Z657,Z657⟩,⟨Z1590,Z5619,Z1590,Z1590⟩,⟨(R u121 Z2953 121),Z6522,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u65 Z840 65),Z5216,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3384,(R (R Z6829 u28 28) u68 68),Z3384,Z3384⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4936 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5366 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 Z2394 126),Z6068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3733,(R (R Z7755 u28 28) u108 108),Z3733,Z3733⟩⟩,⟨⟨Z453,(R (R Z5041 u63 63) u127 127),Z453,Z453⟩,⟨Z1369,(R (R Z5498 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6378,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z4200⟩,⟨⟨(R Z702 u94 94),(R Z5151 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5639 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z3022 57),(R Z6568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z882,(R Z5243 u117 117),Z882,Z882⟩,⟨(R u104 Z2064 104),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3470,(R Z6897 u108 108),Z3470,Z3470⟩,(R Z4831 u76 76)⟩⟩,⟨⟨⟨Z296,Z4953,Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5388 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,Z3780⟩,⟨⟨(R u75 Z538 75),(R (R Z5069 u84 84) u117 117),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u30 Z1455 30),Z5542,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2829,(R Z6420 u98 98),Z2829,Z2829⟩,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5172 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u36 36),Z5736,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 Z3106 116),(R (R Z6640 u99 99) u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4749 u76 76)⟩,⟨⟨Z943,(R Z5281 u117 117),Z943,Z943⟩,⟨(R u57 Z2095 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3524,Z7082,Z3524,Z3524⟩,(R Z4863 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4868 u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5289 u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3550,Z7096,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z306 7),Z4959,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5397 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2489 104),Z6236,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3787⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5075 u84 84) u90 90),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R Z1497 u94 94),Z5557,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6434 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4399⟩,⟨⟨Z761,(R Z5178 u84 84),Z761,Z761⟩,⟨(R Z1790 u36 36),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z3204 126),(R Z6658 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4895 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R Z5314 u90 90),Z1051,Z1051⟩,⟨Z2189,(R Z5988 u68 68),Z2189,Z2189⟩,⟨Z3620,(R (R Z7445 u28 28) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z334,Z4986,Z334,Z334⟩,⟨Z1217,Z5418,Z1217,Z1217⟩,⟨(R u121 Z2547 121),Z6300,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩,⟨⟨Z625,(R Z5106 u84 84),Z625,Z625⟩,⟨Z1556,Z5603,Z1556,Z1556⟩,⟨(R u57 Z2939 57),Z6482,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4564⟩,⟨⟨Z800,(R Z5203 u90 90),Z800,Z800⟩,⟨(R (R Z1949 u46 46) u54 54),Z5777,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3352,(R Z6739 u68 68),Z3352,Z3352⟩,(R (R Z4786 u76 76) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4920 u63 63) u84 84) u127 127),Z158,Z158⟩,⟨Z1106,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1106,Z1106⟩,⟨(R Z2266 u36 36),(R Z6028 u68 68),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3677,(R Z7584 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z418 65),Z5022,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5470,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u116 Z2643 116),Z6354,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4105 u117 117)⟩,⟨⟨Z680,(R Z5138 u84 84),Z680,Z680⟩,⟨(R Z1603 u127 127),(R (R Z5624 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2959 121),(R Z6536 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4659 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5227 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5806 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3412,Z6885,Z3412,Z3412⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4942 u90 90),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5373 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2423,Z6092,Z2423,Z2423⟩,⟨Z3754,(R Z7831 u99 99),Z3754,Z3754⟩⟩,⟨⟨Z461,(R (R Z5050 u63 63) u127 127),Z461,Z461⟩,⟨(R u75 Z1379 75),(R (R Z5508 u63 63) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6398,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z5157 u84 84) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R (R Z5651 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z3047 121),(R Z6586 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5266,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2071 104),(R (R Z5842 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3501,Z6926,Z3501,Z3501⟩,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4872 u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R (R Z5297 u63 63) u127 127),Z971,Z971⟩,⟨Z2136,(R Z5960 u68 68),Z2136,Z2136⟩,⟨Z3569,Z7104,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4965 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1193,Z1193⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨Z564,(R (R (R Z5084 u84 84) u90 90) u117 117),Z564,Z564⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2876 u127 127),Z6446,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z773,(R (R (R Z5186 u63 63) u84 84) u127 127),Z773,Z773⟩,⟨Z1879,Z5754,Z1879,Z1879⟩,⟨Z3317,(R Z6690 u108 108),Z3317,Z3317⟩,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R Z5320 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5996 u68 68),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3644,(R Z7497 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4990 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z5436,Z1228,Z1228⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6310 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R Z647 u109 109),(R Z5112 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1578 u63 63),Z5611,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2946 57),(R Z6494 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z1954 104),(R (R Z5782 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3359,(R (R Z6796 u28 28) u68 68),Z3359,Z3359⟩,(R (R (R Z4791 u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4924,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1115,(R Z5345 u90 90),Z1115,Z1115⟩,⟨(R (R Z2319 u46 46) u61 61),Z6044,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3712,(R Z7591 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5031 u109 109),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5481 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2665 u99 99),(R Z6362 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4139 u84 84)⟩,⟨⟨Z687,(R Z5142 u84 84),Z687,Z687⟩,⟨(R u30 Z1608 30),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2963 121),(R Z6546 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4689 u63 63) u127 127)⟩,⟨⟨Z859,Z5232,Z859,Z859⟩,⟨(R u71 Z2019 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3441,Z6889,Z3441,Z3441⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4946 u90 90),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5377 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2434,Z6114,Z2434,Z2434⟩,Z3759⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5056 u63 63) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5515,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2815 126),Z6406,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4275 u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5161 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z3060 121),(R (R Z6614 u98 98) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4741 u76 76)⟩,⟨⟨Z917,Z5272,Z917,Z917⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5847 u117 117),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3509,(R Z6949 u28 28),Z3509,Z3509⟩,(R (R Z4855 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4883 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5302 u63 63) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5972 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3577,(R Z7167 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z322 71),Z4974,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1199,Z1199⟩,⟨(R u57 Z2518 57),(R Z6268 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨Z605,(R Z5089 u84 84),Z605,Z605⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5576 u63 63) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6460,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4465 u63 63) u127 127)⟩,⟨⟨Z777,(R (R (R Z5191 u63 63) u84 84) u127 127),Z777,Z777⟩,⟨(R Z1920 u117 117),(R (R Z5760 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3322,(R Z6713 u68 68),Z3322,Z3322⟩,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4908 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨Z2248,(R (R Z6004 u68 68) u99 99),Z2248,Z2248⟩,⟨Z3651,Z7513,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z363 71),(R Z5013 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),Z5440,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u116 Z2590 116),(R Z6322 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3863⟩,⟨⟨Z652,(R Z5118 u84 84),Z652,Z652⟩,⟨Z1582,Z5615,Z1582,Z1582⟩,⟨(R u121 Z2950 121),(R Z6508 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4616⟩,⟨⟨(R u1 Z814 1),Z5212,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1975 u98 98),(R (R Z5787 u63 63) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3376,(R Z6803 u68 68),Z3376,Z3376⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5349 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u126 Z2390 126),Z6058,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3722,(R Z7627 u108 108),Z3722,Z3722⟩⟩,⟨⟨Z443,Z5037,Z443,Z443⟩,⟨(R Z1363 u28 28),Z5491,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6370 u98 98),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨Z696,(R Z5148 u84 84),Z696,Z696⟩,⟨Z1638,Z5636,Z1638,Z1638⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6558 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z875,Z5238,Z875,Z875⟩,⟨(R u104 Z2059 104),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3447,(R Z6893 u98 98),Z3447,Z3447⟩,(R (R (R Z4825 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z4950 u90 90),Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6126,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3775⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5063 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5520 u63 63) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2825,Z6414,Z2825,Z2825⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u71 Z740 71),(R (R Z5167 u84 84) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1730,(R (R Z5724 u63 63) u127 127),Z1730,Z1730⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6628 u98 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4745 u76 76)⟩,⟨⟨Z940,(R (R Z5276 u63 63) u127 127),Z940,Z940⟩,⟨(R u57 Z2089 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3519,Z7055,Z3519,Z3519⟩,(R (R Z4860 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4887 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1044,Z1044⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5980 u68 68),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3608,(R (R Z7358 u28 28) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z330 71),Z4981,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R (R Z5413 u90 90) u117 117),Z1205,Z1205⟩,⟨(R u57 Z2525 57),Z6292,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3829⟩,⟨⟨Z618,(R Z5097 u84 84),Z618,Z618⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5581 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u104 Z2914 104),(R Z6468 u99 99),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4531⟩,⟨⟨Z783,(R Z5195 u90 90),Z783,Z783⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨Z3335,(R Z6733 u68 68),Z3335,Z3335⟩,(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4915 u84 84),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1082,(R Z5335 u90 90),Z1082,Z1082⟩,⟨Z2255,(R (R Z6016 u68 68) u108 108),Z2255,Z2255⟩,⟨Z3668,(R (R Z7527 u28 28) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5018,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1274 121),Z5461,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2632,Z6340,Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u30 Z658 30),(R Z5122 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1591,Z5620,Z1591,Z1591⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u65 Z843 65),Z5219,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R Z5798 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3385,(R Z6833 u68 68),Z3385,Z3385⟩,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4937 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5368 u90 90),Z1129,Z1129⟩,⟨(R Z2396 u109 109),(R Z6076 u99 99),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3735,(R (R Z7765 u28 28) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z454,Z5042,Z454,Z454⟩,⟨(R u75 Z1370 75),(R Z5499 u117 117),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6380,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z4211⟩,⟨⟨(R Z703 u94 94),(R Z5152 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5640,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z3032 57),(R Z6570 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨Z884,Z5244,Z884,Z884⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3471,Z6898,Z3471,Z3471⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨Z297,Z4955,Z297,Z297⟩,⟨(R u71 Z1169 71),(R (R (R Z5389 u63 63) u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2461,(R Z6138 u98 98),Z2461,Z2461⟩,Z3782⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R Z5070 u84 84),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨Z1461,Z5549,Z1461,Z1461⟩,⟨Z2837,(R Z6422 u99 99),Z2837,Z2837⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5173 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1782,(R (R Z5737 u63 63) u127 127),Z1782,Z1782⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6642 u99 99),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨Z954,Z5282,Z954,Z954⟩,⟨(R u57 Z2097 57),(R Z5863 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3545,Z7084,Z3545,Z3545⟩,(R (R Z4864 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4869 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5290 u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2119 121),(R Z5954 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3563,(R Z7097 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z314 7),Z4961,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,(R Z5398 u90 90),Z1177,Z1177⟩,⟨(R u104 Z2495 104),Z6240,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3789⟩,⟨⟨Z557,(R (R Z5079 u84 84) u90 90),Z557,Z557⟩,⟨(R Z1498 u94 94),(R (R Z5558 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6436 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4401⟩,⟨⟨Z765,(R Z5181 u84 84),Z765,Z765⟩,⟨Z1791,(R (R Z5751 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u126 Z3205 126),(R Z6660 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z5316 u90 90),Z1054,Z1054⟩,⟨Z2194,(R (R Z5990 u28 28) u68 68),Z2194,Z2194⟩,⟨Z3632,(R Z7447 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z335 7),(R Z4987 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R (R Z5430 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2548 121),Z6304,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840⟩,⟨⟨Z628,(R (R Z5107 u84 84) u109 109),Z628,Z628⟩,⟨Z1574,(R (R Z5607 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2940 57),Z6484,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4567⟩,⟨⟨Z804,(R (R Z5204 u90 90) u117 117),Z804,Z804⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5778 u63 63) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3353,(R Z6745 u68 68),Z3353,Z3353⟩,(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4921 u90 90),Z162,Z162⟩,⟨Z1108,(R Z5341 u90 90),Z1108,Z1108⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3707,(R Z7588 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z421 65),Z5024,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1293 30),(R (R Z5472 u63 63) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u116 Z2644 116),Z6356,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4107 u117 117)⟩,⟨⟨Z682,(R Z5139 u84 84),Z682,Z682⟩,⟨(R Z1604 u127 127),(R Z5626 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2960 121),(R (R Z6538 u28 28) u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4668⟩,⟨⟨(R u65 Z853 65),Z5229,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5807 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3413,Z6886,Z3413,Z3413⟩,(R Z4808 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4943 u90 90),Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R Z5374 u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2425 u63 63),Z6100,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3756⟩,⟨⟨Z462,(R Z5051 u117 117),Z462,Z462⟩,⟨(R u75 Z1384 75),Z5510,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u126 Z2809 126),Z6400,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z5158 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z3048 121),(R Z6588 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4736 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R Z5267 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2072 104),(R Z5843 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3503,Z6932,Z3503,Z3503⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4874 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5299 u117 117),Z973,Z973⟩,⟨Z2140,(R Z5966 u68 68),Z2140,Z2140⟩,⟨Z3570,(R Z7124 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z318 71),Z4966,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1194,(R Z5403 u90 90),Z1194,Z1194⟩,⟨(R u57 Z2512 57),(R Z6256 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R Z572 u28 28),(R (R Z5085 u84 84) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5570,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6448,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z774,(R (R Z5187 u84 84) u117 117),Z774,Z774⟩,⟨Z1885,Z5755,Z1885,Z1885⟩,⟨Z3318,(R Z6692 u108 108),Z3318,Z3318⟩,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4904 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),(R Z5322 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2243,(R (R Z5998 u68 68) u98 98),Z2243,Z2243⟩,⟨Z3645,Z7501,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z340 7),Z5007,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),Z5437,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6312 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3860⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1579 u63 63),Z5612,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2947 57),Z6500,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R Z809 u76 76),Z5208,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1959,(R Z5783 u117 117),Z1959,Z1959⟩,⟨Z3372,(R (R Z6798 u68 68) u98 98),Z3372,Z3372⟩,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4927,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1118,(R Z5346 u90 90),Z1118,Z1118⟩,⟨(R (R Z2320 u46 46) u61 61),Z6048,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3713,(R (R Z7593 u28 28) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5032 u109 109) u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1341,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1341,Z1341⟩,⟨(R u116 Z2693 116),(R Z6364 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4147 u84 84)⟩,⟨⟨Z689,(R Z5143 u84 84),Z689,Z689⟩,⟨(R u30 Z1609 30),Z5632,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2964 121),(R Z6548 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z864,Z5233,Z864,Z864⟩,⟨(R u71 Z2023 71),(R (R Z5816 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3443,Z6890,Z3443,Z3443⟩,(R Z4816 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4947 u90 90),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6118,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3760⟩,⟨⟨(R Z488 u76 76),(R (R Z5057 u84 84) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5516,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2816 126),Z6408,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R u71 Z733 71),(R Z5163 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1717,(R (R Z5716 u63 63) u127 127),Z1717,Z1717⟩,⟨(R Z3069 u127 127),(R Z6618 u98 98),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4742 u76 76)⟩,⟨⟨Z926,(R Z5273 u117 117),Z926,Z926⟩,⟨(R u104 Z2080 104),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3512,(R Z6961 u28 28),Z3512,Z3512⟩,(R Z4857 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4884 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5306 u63 63) u127 127),Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5974 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3579,Z7293,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z324 71),(R Z4975 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1200,(R Z5409 u90 90),Z1200,Z1200⟩,⟨(R u57 Z2521 57),Z6272,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3825⟩,⟨⟨Z606,(R Z5091 u84 84),Z606,Z606⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5577 u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6462 u98 98),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z779,(R (R (R Z5192 u63 63) u84 84) u127 127),Z779,Z779⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5766 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3323,(R Z6715 u68 68),Z3323,Z3323⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4911 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5327 u90 90),Z1077,Z1077⟩,⟨Z2249,(R Z6006 u68 68),Z2249,Z2249⟩,⟨Z3661,Z7516,Z3661,Z3661⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5015,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1234 u84 84),(R (R Z5442 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u116 Z2599 116),(R Z6324 u99 99),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3864⟩,⟨⟨Z653,(R (R Z5119 u84 84) u109 109),Z653,Z653⟩,⟨Z1584,(R (R Z5616 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u121 Z2951 121),Z6512,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4627 u109 109)⟩,⟨⟨(R u1 Z817 1),Z5213,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R (R Z5788 u63 63) u127 127),Z1977,Z1977⟩,⟨Z3378,(R (R Z6808 u28 28) u68 68),Z3378,Z3378⟩,(R (R Z4796 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4934,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5350 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u126 Z2391 126),Z6060,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3725,(R (R Z7693 u28 28) u108 108),Z3725,Z3725⟩⟩,⟨⟨Z450,(R Z5038 u117 117),Z450,Z450⟩,⟨(R (R Z1364 u11 11) u28 28),Z5492,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6374 u99 99),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z699 u94 94),(R (R Z5149 u84 84) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1640,(R (R Z5637 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4711 u117 117)⟩,⟨⟨Z877,Z5240,Z877,Z877⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3449,(R Z6894 u99 99),Z3449,Z3449⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨Z294,(R (R (R Z4951 u63 63) u90 90) u127 127),Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z5383 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2452 u127 127),(R Z6130 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3776⟩,⟨⟨(R u75 Z531 75),(R Z5064 u84 84),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1447,(R Z5538 u117 117),Z1447,Z1447⟩,⟨Z2826,Z6416,Z2826,Z2826⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1734 u36 36),(R Z5727 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6632 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4746 u76 76)⟩,⟨⟨Z941,Z5278,Z941,Z941⟩,⟨(R u57 Z2091 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3521,Z7068,Z3521,Z3521⟩,(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5311 u63 63) u127 127),Z1046,Z1046⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5982 u68 68),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3609,(R Z7401 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z331 71),Z4982,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1206,Z1206⟩,⟨(R u121 Z2535 121),Z6294,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨Z620,(R (R (R Z5101 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨(R u30 Z1521 30),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6470,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,(R Z4537 u117 117)⟩,⟨⟨Z787,(R Z5198 u90 90),Z787,Z787⟩,⟨Z1931,Z5771,Z1931,Z1931⟩,⟨Z3337,(R Z6734 u68 68),Z3337,Z3337⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4916 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5336 u90 90) u117 117),Z1088,Z1088⟩,⟨Z2258,(R Z6018 u68 68),Z2258,Z2258⟩,⟨Z3672,(R Z7561 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z387,Z5019,Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2634 u52 52),Z6348,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3881⟩,⟨⟨Z663,(R (R Z5123 u84 84) u117 117),Z663,Z663⟩,⟨Z1600,(R Z5621 u117 117),Z1600,Z1600⟩,⟨(R u121 Z2955 121),Z6530,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5221 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),Z5800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3386,(R (R Z6835 u68 68) u108 108),Z3386,Z3386⟩,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4938 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5370 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,Z6078,Z2401,Z2401⟩,⟨Z3737,(R Z7767 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z456,(R (R Z5046 u63 63) u127 127),Z456,Z456⟩,⟨Z1372,(R (R Z5502 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2735,(R Z6386 u108 108),Z2735,Z2735⟩,Z4231⟩,⟨⟨(R Z704 u94 94),(R (R Z5153 u84 84) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5642 u63 63) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z3033 57),(R Z6574 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z897,Z5245,Z897,Z897⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3472,Z6900,Z3472,Z3472⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨Z298,Z4956,Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R Z5392 u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6148,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3783⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z5071 u84 84),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨Z1487,(R (R Z5550 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2838,(R Z6424 u99 99),Z2838,Z2838⟩,Z4383⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5174 u84 84) u117 117),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1787 u36 36),(R (R Z5742 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6644 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z958,Z5283,Z958,Z958⟩,⟨(R u57 Z2099 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3546,Z7086,Z3546,Z3546⟩,(R Z4865 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26517 ok26517)
