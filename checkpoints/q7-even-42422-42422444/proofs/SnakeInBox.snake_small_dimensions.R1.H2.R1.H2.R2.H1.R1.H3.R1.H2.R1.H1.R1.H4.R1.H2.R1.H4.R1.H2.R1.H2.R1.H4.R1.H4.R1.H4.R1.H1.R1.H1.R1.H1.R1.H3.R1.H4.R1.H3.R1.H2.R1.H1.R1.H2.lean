import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s27044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682724392) (lf 90117) (lf 90117)) (node (lf 4228259887) (lf 1144030862041055296) (lf 4228259887) (lf 4228259887)) (node (lf 69825498701855) (lf 8191237149027105013768) (lf 69825498701855) (lf 69825498701855)) (lf 3424567)) (node (node (lf 5435957261) (lf 9371765739143089799212) (lf 5435957261) (lf 5435957261)) (node (lf 532525) (lf 131948912345164) (lf 532525) (lf 532525)) (node (lf 16644964582) (lf 7231862348601457147924) (lf 16644964582) (lf 16644964582)) (lf 3285391)) (node (node (lf 828750302433935496) (lf 1035927976698888244) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12175328511995280900106) (lf 9371981940512506298464) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 811059) (lf 6494019616045590200356) (lf 811059) (lf 811059)) (lf 116553870213127)) (node (node (lf 12013887651) (lf 1144040757645852724) (lf 12013887651) (lf 12013887651)) (node (lf 9003002018649834406084) (lf 134702523744288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 1071964475802632260) (lf 3195139) (lf 3195139)) (lf 8264961085922410414108))) (node (node (node (lf 872488965) (lf 128649974513704) (lf 872488965) (lf 872488965)) (node (lf 91882494582086001678942224) (lf 123152013983808) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332689952801) (lf 972858892767887372) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 10403111059) (lf 94564711497772) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690218) (lf 972867689532129302) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3408249)) (node (node (lf 18143888236557) (lf 116553870311476) (lf 18143888236557) (lf 18143888236557)) (node (lf 1712327) (lf 1103472077786349576) (lf 1712327) (lf 1712327)) (node (lf 2023543) (lf 972881984123027492) (lf 2023543) (lf 2023543)) (lf 128649974611979)) (node (node (lf 56628540137507) (lf 1116992771199598646) (lf 56628540137507) (lf 56628540137507)) (node (lf 119311441649815) (lf 1103490771766001706) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 972891881472655422) (lf 3260685) (lf 3260685)) (lf 1008892084881031196))) (node (node (node (lf 11074183301) (lf 1080981565829988392) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 1117021358502264896) (lf 1466531) (lf 1466531)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 14295474325) (lf 8855401020266358947884) (lf 14295474325) (lf 14295474325)) (node (lf 55530505150531) (lf 9371927891819419615318) (lf 55530505150531) (lf 55530505150531)) (node (lf 110621361578709332567834670) (lf 972865490777276442) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 85767007469579)) (node (node (lf 720662262378037388) (lf 1080980466318344244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16175079633) (lf 1103473177566429196) (lf 16175079633) (lf 16175079633)) (node (lf 17114783959) (lf 909828290939273254) (lf 17114783959) (lf 17114783959)) (lf 1080992560946429963)) (node (node (lf 1333088032240467976) (lf 963870382527004726) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16711885013) (lf 1103496271203270726) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 999917878088810570) (lf 3326231) (lf 3326231)) (lf 1008892085149630492))) (node (node (node (lf 1155085) (lf 954857684640104492) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 1080981565829988428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848296484) (lf 972886380558991372) (lf 195719848296484) (lf 195719848296484)) (lf 3375461)) (node (node (lf 10805764233) (lf 1080958476085919788) (lf 10805764233) (lf 10805764233)) (node (lf 12027736550504384708614) (lf 8634085152666482901082) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974385) (lf 828759099197227040) (lf 1974385) (lf 1974385)) (lf 116553870114827)) (node (node (lf 53330676293649) (lf 1117012562409111604) (lf 53330676293649) (lf 53330676293649)) (node (lf 14698569923) (lf 134704671129620) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 936849889374634032) (lf 1941725) (lf 1941725)) (lf 819740897712701468)) (node (node (lf 26941055082509) (lf 119852807848000) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410684874907) (lf 7231871349203642138632) (lf 120410684874907) (lf 120410684874907)) (lf 3424553) (lf 954857684640038952)))) (node (node (node (node (lf 548875) (lf 139646432870440) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 1035945568885194816) (lf 7449468971) (lf 7449468971)) (node (lf 123710025195735) (lf 5682263784414951669772) (lf 123710025195735) (lf 123710025195735)) (lf 3408193)) (node (node (lf 3288604689) (lf 981879282807078956) (lf 3288604689) (lf 3288604689)) (node (lf 368669) (lf 1117019159478976588) (lf 368669) (lf 368669)) (node (lf 2031856) (lf 7674593213570546450452) (lf 2031856) (lf 2031856)) (lf 3408241)) (node (node (lf 972878685320429704) (lf 1144014369366392884) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15772377291) (lf 9372026976508780085344) (lf 15772377291) (lf 15772377291)) (node (lf 2007267) (lf 7305703376888051138596) (lf 2007267) (lf 2007267)) (lf 123151745286155)) (node (node (lf 29140078370853) (lf 1117024657037197364) (lf 29140078370853) (lf 29140078370853)) (node (lf 9003002018649834291348) (lf 134702523777060) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163)) (lf 85767007764508))) (node (node (node (lf 1409392645) (lf 116553870311464) (lf 1409392645) (lf 1409392645)) (node (lf 16107577516) (lf 1117015860944044096) (lf 16107577516) (lf 16107577516)) (node (lf 193520556703776) (lf 828747003226963980) (lf 193520556703776) (lf 193520556703776)) (lf 3375437)) (node (node (lf 14161240211) (lf 1116987273641558060) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1117009263874310228) (lf 13356277955) (lf 13356277955)) (node (lf 16175177963) (lf 972874286601994262) (lf 16175177963) (lf 16175177963)) (lf 3506553)) (node (node (lf 1946378253) (lf 6711509044) (lf 1946378253) (lf 1946378253)) (node (lf 1827019) (lf 134702523547656) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 972886382169604132) (lf 8121147447) (lf 8121147447)) (lf 1144030862041055243)) (node (node (lf 88859811120685952352403462) (lf 981884780365316150) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9076798002144061571222) (lf 134703329247300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 7674755369545411149892) (lf 3244303) (lf 3244303)) (lf 1116978477548535836))) (node (node (node (lf 188423) (lf 123152013983784) (lf 188423) (lf 188423)) (node (lf 3557072917) (lf 1144050653250650176) (lf 3557072917) (lf 3557072917)) (node (lf 7181492323) (lf 828755799320117260) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 47832446984211) (lf 8634058105779951190060) (lf 47832446984211) (lf 47832446984211)) (node (lf 6778691653) (lf 9150593984532266614870) (lf 6778691653) (lf 6778691653)) (node (lf 13503584176538450182190) (lf 7453250302382673575962) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 5100601355)) (node (node (lf 990879889489035404) (lf 1008923970718318644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6107603027) (lf 1103496267310956556) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 1071957877524906022) (lf 16577650871) (lf 16577650871)) (lf 85766202261532)) (node (node (lf 10994736874783047434250) (lf 9150566945342316298294) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232909905995) (lf 1103503968455868496) (lf 52232909905995) (lf 52232909905995)) (lf 3277083) (lf 9371954881531346681884))) (node (node (node (lf 81000834017446539126980612) (lf 94564711301164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 119853479051340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400242012121219110) (lf 8781559983183671934988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506533)) (node (node (lf 14563860617) (lf 8855473077860397006892) (lf 14563860617) (lf 14563860617)) (node (lf 5436399685) (lf 1035947767908565082) (lf 5436399685) (lf 5436399685)) (node (lf 1657386792661942320) (lf 891813892027105312) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 126450682724363)) (node (node (lf 15033704604) (lf 1053965465221333044) (lf 15033704604) (lf 15033704604)) (node (lf 46734814781461) (lf 1103478675795738646) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640414) (lf 972885283463266352) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 963856087936040988)) (node (node (lf 95119232770189) (lf 128649974612032) (lf 95119232770189) (lf 95119232770189)) (node (lf 990912328639266970) (lf 972874285662470152) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244331) (lf 1035922479140667432)))) (node (node (node (node (lf 1204357) (lf 1053942375476805672) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 1144031961552699456) (lf 1450033) (lf 1450033)) (node (lf 140202833862871) (lf 6272559594774731063308) (lf 140202833862871) (lf 140202833862871)) (lf 3227975)) (node (node (lf 1543675923) (lf 1053936877918748716) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 1144046255204073548) (lf 17114325175) (lf 17114325175)) (node (lf 1630363545429098538) (lf 891813891221798932) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506545)) (node (node (lf 85232590831888008332066826) (lf 119852807749684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336231399437) (lf 9371999958209550696550) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 855785095276511268) (lf 2023635) (lf 2023635)) (lf 128649974513671)) (node (node (lf 55528357404677) (lf 954863182198341686) (lf 55528357404677) (lf 55528357404677)) (node (lf 52232641372183) (lf 134704671260708) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 118761215950928) (lf 3547567) (lf 3547567)) (lf 1008892084880932892))) (node (node (node (lf 4630814725) (lf 136347495530536) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 131948912345152) (lf 3691421747) (lf 3691421747)) (node (lf 123709890961569) (lf 7674539165976971395084) (lf 123709890961569) (lf 123709890961569)) (lf 3490125)) (node (node (lf 46731190509573) (lf 8486457131592242069548) (lf 46731190509573) (lf 46731190509573)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 1071957876451164182) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 1946329101) (lf 136347495530548) (lf 1946329101) (lf 1946329101)) (node (lf 1958111) (lf 1103492968507588616) (lf 1958111) (lf 1958111)) (node (lf 7986798679) (lf 1071975469576732708) (lf 7986798679) (lf 7986798679)) (lf 119853479051275)) (node (node (lf 126456052375714) (lf 1080963973643862070) (lf 126456052375714) (lf 126456052375714)) (node (lf 123709622509781) (lf 1103496270666399806) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195157) (lf 8781587035567761784900) (lf 3195157) (lf 3195157)) (lf 8043744272225569259548))) (node (node (node (lf 2751537157) (lf 126450683117608) (lf 2751537157) (lf 2751537157)) (node (lf 11437512784544503578662) (lf 1035944469373550668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007331) (lf 882806691430170636) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 1008900881242652716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 116561454579844) (lf 1144031961552814166) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203907735783) (lf 936849887898239002) (lf 140203907735783) (lf 140203907735783)) (lf 94563100622859)) (node (node (lf 6375612447) (lf 1080981565829988404) (lf 6375612447) (lf 6375612447)) (node (lf 6107586579) (lf 1103473178103300116) (lf 6107586579) (lf 6107586579)) (node (lf 25233924214) (lf 972886382303821862) (lf 25233924214) (lf 25233924214)) (lf 85768618180636)) (node (node (lf 128654404575394) (lf 1053942375477182518) (lf 128654404575394) (lf 128654404575394)) (node (lf 1558297154224209946) (lf 828747002958528520) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211553) (lf 1116978477548732444))) (node (node (node (lf 11544002701) (lf 1116987273641361452) (lf 11544002701) (lf 11544002701)) (node (lf 12819259547) (lf 1144034160575987788) (lf 12819259547) (lf 12819259547)) (node (lf 16577847527) (lf 7674539170375017906196) (lf 16577847527) (lf 16577847527)) (lf 3424615)) (node (node (lf 14563942549) (lf 9372026947921477763116) (lf 14563942549) (lf 14563942549)) (node (lf 180325276237892) (lf 9371999951612480929882) (lf 180325276237892) (lf 180325276237892)) (node (lf 16175194289) (lf 972886381901168672) (lf 16175194289) (lf 16175194289)) (lf 136347495333899)) (node (node (lf 2886000675) (lf 126450683117620) (lf 2886000675) (lf 2886000675)) (node (lf 186922681532436) (lf 1103496267982045206) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204310257855) (lf 891817192172601406) (lf 140204310257855) (lf 140204310257855)) (lf 1035913683047710748)) (node (node (lf 130304007577741) (lf 963886874261880896) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101305045) (lf 936849886690279432) (lf 15101305045) (lf 15101305045)) (lf 3244337) (lf 100059182432296)))) (node (node (node (node (lf 1597587) (lf 119852807749672) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 1053962166686400576) (lf 62125695672361) (lf 62125695672361)) (node (lf 17114587355) (lf 7231790286609372577804) (lf 17114587355) (lf 17114587355)) (lf 3408201)) (node (node (lf 10134659219) (lf 954857684640301100) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 9150548947436481200212) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407546245323) (lf 972891878654083092) (lf 131407546245323) (lf 131407546245323)) (lf 3473779)) (node (node (lf 14698127515) (lf 128649974513716) (lf 14698127515) (lf 14698127515)) (node (lf 1495239061920104460) (lf 1103463281693196296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 118759605174308) (lf 1728691) (lf 1728691)) (lf 139646432968715)) (node (node (lf 11544076420) (lf 100062269538358) (lf 11544076420) (lf 11544076420)) (node (lf 119311441748167) (lf 1103496269055787046) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 130856380727406) (lf 3227913) (lf 3227913)) (lf 1080949679992602652))) (node (node (node (lf 13221568645) (lf 1117009263874179112) (lf 13221568645) (lf 13221568645)) (node (lf 11289650596080848748562) (lf 1080990361923141696) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1013431976714764448) (lf 7305631306099873546252) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424597)) (node (node (lf 10182981046450943836164) (lf 8043744281021662281772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15235375299) (lf 8486484176279750525014) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574823) (lf 7231844337501482516506) (lf 69826572574823) (lf 69826572574823)) (lf 3473791)) (node (node (lf 121506572230805) (lf 1008922871206674484) (lf 121506572230805) (lf 121506572230805)) (node (lf 62128917192781) (lf 1103512759717183496) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 972874287675736102) (lf 16712130791) (lf 16712130791)) (lf 1053965465221333003)) (node (node (lf 22542605918217) (lf 8486457137089800208438) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101272279) (lf 1103492972534120516) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 999917877820375110) (lf 3211543) (lf 3211543)) (lf 8265123215508996046876))) (node (node (node (lf 106507) (lf 1144046255204073512) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 1144030862041055308) (lf 101717107859607) (lf 101717107859607)) (node (lf 195719848542276) (lf 118759604977676) (lf 195719848542276) (lf 195719848542276)) (lf 3440993)) (node (node (lf 117659959222418) (lf 9150593961442522431532) (lf 117659959222418) (lf 117659959222418)) (node (lf 14228693124) (lf 9372026971011221946454) (lf 14228693124) (lf 14228693124)) (node (lf 16040943847) (lf 7305649331493499338784) (lf 16040943847) (lf 16040943847)) (lf 4295393287)) (node (node (lf 6375596055) (lf 119853479051316) (lf 6375596055) (lf 6375596055)) (node (lf 14295916691) (lf 1103489670777962516) (lf 14295916691) (lf 14295916691)) (node (lf 16711884985) (lf 118759605223466) (lf 16711884985) (lf 16711884985)) (lf 7822194192156302082076)) (node (node (lf 3020251173) (lf 9372026953419035902006) (lf 3020251173) (lf 3020251173)) (node (lf 121510733439131) (lf 828752500516749320) (lf 121510733439131) (lf 121510733439131)) (lf 3227943) (lf 9371999917527620468764))) (node (node (node (lf 9961448981879765155846) (lf 7822239236948668891180) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12752142490) (lf 1117015860944044108) (lf 12752142490) (lf 12752142490)) (node (lf 15503777959) (lf 7305631310497920057364) (lf 15503777959) (lf 15503777959)) (lf 3391851)) (node (node (lf 12416458889) (lf 963870381587218484) (lf 12416458889) (lf 12416458889)) (node (lf 1663051) (lf 1053965465221365856) (lf 1663051) (lf 1663051)) (node (lf 1085498367919390896) (lf 8191291205416773091360) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 954863182198259723)) (node (node (lf 15235063971) (lf 139646433263668) (lf 15235063971) (lf 15235063971)) (node (lf 117112149942421) (lf 134702523695130) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204243140798) (lf 909834889216999492) (lf 140204243140798) (lf 140204243140798)) (lf 1144000075715215388)) (node (node (lf 1062944631225090188) (lf 1035944469373550656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1826911) (lf 972881982243979272) (lf 1826911) (lf 1826911)) (lf 3506485) (lf 117653515960360))))) (node (node (node (node (node (lf 286725) (lf 128649974415400) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 981902372551442496) (lf 7449485359) (lf 7449485359)) (node (lf 69825364451415) (lf 972886380290555912) (lf 69825364451415) (lf 69825364451415)) (lf 3522871)) (node (node (lf 2214731785) (lf 94563100786732) (lf 2214731785) (lf 2214731785)) (node (lf 532509) (lf 136347495727180) (lf 532509) (lf 532509)) (node (lf 16644964582) (lf 7305649324896429572116) (lf 16644964582) (lf 16644964582)) (lf 3309935)) (node (node (lf 972865490509791368) (lf 1053942375476805684) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12175328519691929477130) (lf 9150639026026098540640) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 679987) (lf 828755800930730020) (lf 679987) (lf 679987)) (lf 116553870213131)) (node (node (lf 15235113123) (lf 1080992560946430004) (lf 15235113123) (lf 15235113123)) (node (lf 9003002018649834406036) (lf 1103486373048336416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 909835988728627270) (lf 3227907) (lf 3227907)) (lf 819740900799725596))) (node (node (node (lf 1409359877) (lf 131948912050216) (lf 1409359877) (lf 1409359877)) (node (lf 91882494649641645491159056) (lf 1035951066443415616) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 193520556818512) (lf 8191020978444014092300) (lf 193520556818512) (lf 193520556818512)) (lf 3195211)) (node (node (lf 12013723795) (lf 1035922479140929580) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 1035944469373681748) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458493610) (lf 828753600967917590) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424633)) (node (node (lf 2214830107) (lf 117653516156980) (lf 2214830107) (lf 2214830107)) (node (lf 1827025) (lf 1103473177297993736) (lf 1827025) (lf 1827025)) (node (lf 8523817079) (lf 7674728330355460833316) (lf 8523817079) (lf 8523817079)) (lf 131948912148491)) (node (node (lf 88858040197222780681601030) (lf 1144014369366474806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122609976533143) (lf 1103496269324222506) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 999917877283504190) (lf 3326221) (lf 3326221)) (lf 85768618475548))) (node (node (node (lf 13221666949) (lf 1117010363385823272) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 1144042956669141056) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 7305649320498383061004) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 14295408773) (lf 9150548925446248644652) (lf 14295408773) (lf 14295408773)) (node (lf 55531042021443) (lf 1008923970986836054) (lf 55531042021443) (lf 55531042021443)) (node (lf 13503521126143666995246) (lf 972867689800564762) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 954848888546885643)) (node (node (lf 990879889489084564) (lf 1117009263874179124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16107962577) (lf 134702523580428) (lf 16107962577) (lf 16107962577)) (node (lf 17114783927) (lf 936849888703545382) (lf 17114783927) (lf 17114783927)) (lf 1144046255204073483)) (node (node (lf 1400875) (lf 9150548930943806783542) (lf 1400875) (lf 1400875)) (node (lf 16711950553) (lf 134704671539270) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 999917878491463760) (lf 3162395) (lf 3162395)) (lf 8486511165991677591580))) (node (node (node (lf 42334217805837) (lf 963864884029063212) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1117010363385823308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 7674755338759085572108) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 12416458903) (lf 1116987273641754668) (lf 12416458903) (lf 12416458903)) (node (lf 14430036163) (lf 8855446081551400173658) (lf 14430036163) (lf 14430036163)) (node (lf 62129856716849) (lf 7674638256163890004000) (lf 62129856716849) (lf 62129856716849)) (lf 117653515960331)) (node (node (lf 10625612834976808796176) (lf 1144034160575987764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14698569875) (lf 1103512760522489876) (lf 14698569875) (lf 14698569875)) (node (lf 16376496348) (lf 118759605272624) (lf 16376496348) (lf 16376496348)) (lf 85766202359836)) (node (node (lf 3020201997) (lf 123151745384512) (lf 3020201997) (lf 3020201997)) (node (lf 999920078253867210) (lf 972868788104249352) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522857) (lf 963864884028997672)))) (node (node (node (node (lf 286739) (lf 100059853537320) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 1053959967663112256) (lf 4228243495) (lf 4228243495)) (node (lf 15101321435) (lf 5903624713299868942348) (lf 15101321435) (lf 15101321435)) (lf 3506497)) (node (node (lf 5436088337) (lf 1008900880973955116) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 1117021358502264908) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 828759098391920660) (lf 1925227) (lf 1925227)) (lf 3441009)) (node (node (lf 972878685320413320) (lf 5100798004) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 128657491845314) (lf 9372063005305799114848) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007251) (lf 7453277329477995986980) (lf 2007251) (lf 2007251)) (lf 6711410695)) (node (node (lf 55528357437477) (lf 1144046255204073524) (lf 55528357437477) (lf 55528357437477)) (node (lf 1761367) (lf 1103489671851704356) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935)) (lf 954848888547180572))) (node (node (node (lf 2483134469) (lf 123151745384488) (lf 2483134469) (lf 2483134469)) (node (lf 1966257) (lf 1144037459110920256) (lf 1966257) (lf 1966257)) (node (lf 123710025212113) (lf 7231817308207136849932) (lf 123710025212113) (lf 123710025212113)) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 1144008871808434220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1144030862041186388) (lf 13624713411) (lf 13624713411)) (node (lf 15906726061) (lf 882806692101259286) (lf 15906726061) (lf 15906726061)) (lf 3187075)) (node (node (lf 18143888187405) (lf 126450682921012) (lf 18143888187405) (lf 18143888187405)) (node (lf 1958091) (lf 1103486371437723656) (lf 1958091) (lf 1958091)) (node (lf 8523800679) (lf 972888581192892452) (lf 8523800679) (lf 8523800679)) (lf 1053959967663112203)) (node (node (lf 127005875298467) (lf 1008906378532192310) (lf 127005875298467) (lf 127005875298467)) (node (lf 9076770979996205891734) (lf 134703463465030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 972888583340376132) (lf 3260687) (lf 3260687)) (lf 1144000075715411996))) (node (node (node (lf 319495) (lf 1035951066443415592) (lf 319495) (lf 319495)) (node (lf 1387137825643986964) (lf 981901273039798348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181459491) (lf 7453250294686092181516) (lf 7181459491) (lf 7181459491)) (lf 3440987)) (node (node (lf 10256632915856606773254) (lf 8855419034664868462636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042086981) (lf 9371954913417183887446) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192090855) (lf 7453277323980437848090) (lf 132507192090855) (lf 132507192090855)) (lf 94561490010119)) (node (node (lf 2214846491) (lf 117654455762996) (lf 2214846491) (lf 2214846491)) (node (lf 5704933443) (lf 134704671064076) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7231979452087373643814) (lf 2039929) (lf 2039929)) (lf 954848888546983964)) (node (node (lf 11611234467) (lf 1008906378800791606) (lf 11611234467) (lf 11611234467)) (node (lf 52232909840411) (lf 1103512764549021776) (lf 52232909840411) (lf 52232909840411)) (lf 3293467) (lf 1035913683048103964))) (node (node (node (lf 95118293049477) (lf 1035922479140732972) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 1035947767908483148) (lf 16711622839) (lf 16711622839)) (node (lf 13208400238163494748198) (lf 828747003763834900) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539301)) (node (node (lf 14564139159) (lf 9371981911925203976236) (lf 14564139159) (lf 14564139159)) (node (lf 4765294601) (lf 1053962166686482522) (lf 4765294601) (lf 4765294601)) (node (lf 202317723467824) (lf 936849888300892192) (lf 202317723467824) (lf 202317723467824)) (lf 128649974415367)) (node (node (lf 1335331) (lf 1080987063388209204) (lf 1335331) (lf 1335331)) (node (lf 186922681647172) (lf 134702523662358) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563640382) (lf 972886382974910512) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 981870486713958428)) (node (node (lf 130303739125901) (lf 131948912148544) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101305051) (lf 882806691161735176) (lf 15101305051) (lf 15101305051)) (lf 3309867) (lf 1080958476085461032)))) (node (node (node (node (lf 1335429) (lf 5100797992) (lf 1335429) (lf 1335429)) (node (lf 35737416622125) (lf 1008926169741606976) (lf 35737416622125) (lf 35737416622125)) (node (lf 17114603743) (lf 6493920523659648335884) (lf 17114603743) (lf 17114603743)) (lf 3260743)) (node (node (lf 1812111379) (lf 1080958476085624876) (lf 1812111379) (lf 1812111379)) (node (lf 17047216310) (lf 1144050653250650188) (lf 17047216310) (lf 17047216310)) (node (lf 1630363545428901930) (lf 936849887495585812) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359091)) (node (node (lf 10404368998033136959498) (lf 123151745286196) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535388872717) (lf 9372026982006338224234) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 882806693040783396) (lf 2023603) (lf 2023603)) (lf 128649974513675)) (node (node (lf 94569074278532) (lf 963870381587300406) (lf 94569074278532) (lf 94569074278532)) (node (lf 65426780905495) (lf 1103475378334548006) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 999913478834339920) (lf 3383707) (lf 3383707)) (lf 85768618377244))) (node (node (node (lf 9463472261) (lf 963886874261880872) (lf 9463472261) (lf 9463472261)) (node (lf 3557187619) (lf 136347495727168) (lf 3557187619) (lf 3557187619)) (node (lf 123709890896033) (lf 972862191302819852) (lf 123709890896033) (lf 123709890896033)) (lf 3342673)) (node (node (lf 46732801187861) (lf 8634031084182186917932) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161600707) (lf 9372062998708729348180) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 972885281718435862) (lf 62129856929895) (lf 62129856929895)) (lf 3383707)) (node (node (lf 88521223397517) (lf 139646433067060) (lf 88521223397517) (lf 88521223397517)) (node (lf 1712209) (lf 1103496267042521096) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647)) (lf 1053962166686400523)) (node (node (lf 15436529831) (lf 1116992771199696950) (lf 15436529831) (lf 15436529831)) (node (lf 136903762043093) (lf 134704671473726) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227925) (lf 999917877686157380) (lf 3227925) (lf 3227925)) (lf 963856088875843612))) (node (node (node (lf 2751602697) (lf 136347495727144) (lf 2751602697) (lf 2751602697)) (node (lf 11437512780695877238806) (lf 1053958868151468108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772442819) (lf 891813890684928012) (lf 15772442819) (lf 15772442819)) (lf 3342687)) (node (node (lf 12282159251) (lf 8486511174787770613804) (lf 12282159251) (lf 12282159251)) (node (lf 13222035588) (lf 9150639020528540401750) (lf 13222035588) (lf 13222035588)) (node (lf 16175194343) (lf 7674728324857902694426) (lf 16175194343) (lf 16175194343)) (lf 954857684640038923)) (node (node (lf 2080595991) (lf 1117010363385823284) (lf 2080595991) (lf 2080595991)) (node (lf 14430150867) (lf 1103475377126588436) (lf 14430150867) (lf 14430150867)) (node (lf 3080313) (lf 972891879862042662) (lf 3080313) (lf 3080313)) (lf 1144000075715117084)) (node (node (lf 1417261) (lf 1144014369366769718) (lf 1417261) (lf 1417261)) (node (lf 1558295504352788506) (lf 828750301493461000) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244321) (lf 1144000075715608604))) (node (node (node (lf 139275) (lf 1144008871808237612) (lf 139275) (lf 139275)) (node (lf 12819194011) (lf 123152013983820) (lf 12819194011) (lf 12819194011)) (node (lf 16040911047) (lf 972862191839690772) (lf 16040911047) (lf 16040911047)) (lf 3457383)) (node (node (lf 12416360585) (lf 100059853537332) (lf 12416360585) (lf 12416360585)) (node (lf 180324605132808) (lf 9372026973210245202010) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175177937) (lf 7674755349754201849888) (lf 16175177937) (lf 16175177937)) (lf 139646432870411)) (node (node (lf 11208532131) (lf 128649974808628) (lf 11208532131) (lf 11208532131)) (node (lf 119311307530437) (lf 134704671146006) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773386943) (lf 118760007991358) (lf 140203773386943) (lf 140203773386943)) (lf 1053928081825628188)) (node (node (lf 792728653582860428) (lf 981901273039798336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101304989) (lf 118759604944904) (lf 15101304989) (lf 15101304989)) (lf 3309875) (lf 4295393320)))) (node (node (node (node (lf 1597603) (lf 123151745286184) (lf 1597603) (lf 1597603)) (node (lf 62126769446957) (lf 1080983764853276736) (lf 62126769446957) (lf 62126769446957)) (node (lf 17114587351) (lf 7305577262904345001996) (lf 17114587351) (lf 17114587351)) (lf 3424585)) (node (node (lf 10403094675) (lf 963864884029259820) (lf 10403094675) (lf 10403094675)) (node (lf 4362477601) (lf 8634058127770183745620) (lf 4362477601) (lf 4362477601)) (node (lf 130307900137643) (lf 828752501456273430) (lf 130307900137643) (lf 130307900137643)) (lf 3506547)) (node (node (lf 119857237680274) (lf 131948912050228) (lf 119857237680274) (lf 119857237680274)) (node (lf 1495237412451287052) (lf 1103464381204840456) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108019663920054450) (lf 999900283352629284) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 119852807847947)) (node (node (lf 30239321546787) (lf 1035927976698970166) (lf 30239321546787) (lf 30239321546787)) (node (lf 122610110881991) (lf 134704671277094) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178765) (lf 1071978769453793374) (lf 3178765) (lf 3178765)) (lf 1116978477548437532))) (node (node (node (lf 10000375941) (lf 1008923970718318632) (lf 10000375941) (lf 10000375941)) (node (lf 1499315) (lf 1117019159478976576) (lf 1499315) (lf 1499315)) (node (lf 1013431976714698912) (lf 7453205258689818394636) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473749)) (node (node (lf 10537312403) (lf 8265105209906579554348) (lf 10537312403) (lf 10537312403)) (node (lf 8338874188302428700867) (lf 8634058128869695373398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574767) (lf 7305631313796454940698) (lf 69826572574767) (lf 69826572574767)) (lf 3506559)) (node (node (lf 121506572230797) (lf 116554944118836) (lf 121506572230797) (lf 121506572230797)) (node (lf 7584096337) (lf 1103463281961631756) (lf 7584096337) (lf 7584096337)) (node (lf 16712130775) (lf 855785095410728998) (lf 16712130775) (lf 16712130775)) (lf 1080987063388209163)) (node (node (lf 26940786663433) (lf 9150539923744552026166) (lf 26940786663433) (lf 26940786663433)) (node (lf 16711885015) (lf 1103496271069052996) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 8781650087062056714310) (lf 3227927) (lf 3227927)) (lf 8486484144393913319452))) (node (node (node (lf 221195) (lf 819749693805723692) (lf 221195) (lf 221195)) (node (lf 135802102669479) (lf 981902372551442508) (lf 135802102669479) (lf 135802102669479)) (node (lf 195719848542244) (lf 1071957875780075532) (lf 195719848542244) (lf 195719848542244)) (lf 3473761)) (node (node (lf 10805764245) (lf 9371954890327439704108) (lf 10805764245) (lf 10805764245)) (node (lf 1630279) (lf 9372062999808240975958) (lf 1630279) (lf 1630279)) (node (lf 17114718443) (lf 972867690203217952) (lf 17114718443) (lf 17114718443)) (lf 4295393291)) (node (node (lf 6375858207) (lf 1035947767908483124) (lf 6375858207) (lf 6375858207)) (node (lf 14698602707) (lf 1103490770289606676) (lf 14698602707) (lf 14698602707)) (node (lf 1121531563521802424) (lf 855785096081817648) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 774704904525938716)) (node (node (lf 24741897609229) (lf 9372062982216054931510) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733373595) (lf 7231862342004387381256) (lf 121510733373595) (lf 121510733373595)) (lf 3260711) (lf 94561490010152))) (node (node (node (lf 1140957193) (lf 8043600165833586163756) (lf 1140957193) (lf 1140957193)) (node (lf 12752076954) (lf 1144037459110920268) (lf 12752076954) (lf 12752076954)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191)) (lf 3441003)) (node (node (lf 14563942537) (lf 981884780365135924) (lf 14563942537) (lf 14563942537)) (node (lf 58829979623499) (lf 1080987063388242016) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947)) (lf 1008906378532012043)) (node (node (lf 11476983971) (lf 1053968763756265524) (lf 11476983971) (lf 11476983971)) (node (lf 121510599237829) (lf 134704671178778) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203706269886) (lf 936856486981271620) (lf 140203706269886) (lf 140203706269886)) (lf 819740898383806492)) (node (node (lf 1062946280693858444) (lf 1053958868151468096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332690034775) (lf 7305793433487435923464) (lf 53332690034775) (lf 53332690034775)) (lf 3522869) (lf 119852807651368))))) (node (node (node (node (node (lf 155659) (lf 131948911951912) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 1008923970718318656) (lf 3154468903) (lf 3154468903)) (node (lf 69825364451359) (lf 972891877848776712) (lf 69825364451359) (lf 69825364451359)) (lf 3309887)) (node (node (lf 3288473609) (lf 954857684640202796) (lf 3288473609) (lf 3288473609)) (node (lf 434221) (lf 139646433263692) (lf 434221) (lf 434221)) (node (lf 1966310) (lf 972867689397911572) (lf 1966310) (lf 1966310)) (lf 3342703)) (node (node (lf 972878685320429716) (lf 1080963973643681844) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12175328519691862294538) (lf 9371999954911015813216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1666396739890462770) (lf 828759099465662500) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117653516058635)) (node (node (lf 1351717) (lf 1117021358502264884) (lf 1351717) (lf 1351717)) (node (lf 9002984002601856041108) (lf 1103496268653133856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260675) (lf 936857586492899398) (lf 3260675) (lf 3260675)) (lf 8486322014807327686684))) (node (node (node (lf 2483101701) (lf 136347495432232) (lf 2483101701) (lf 2483101701)) (node (lf 1450156) (lf 1053965465221333056) (lf 1450156) (lf 1450156)) (node (lf 193520556818464) (lf 8781316788803793485836) (lf 193520556818464) (lf 193520556818464)) (lf 3293515)) (node (node (lf 14161207443) (lf 1053936877918847020) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 1053958868151599188) (lf 5033746499) (lf 5033746499)) (node (lf 1062978719843958954) (lf 828759098526138390) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3449251)) (node (node (lf 15944730714125) (lf 119852807847988) (lf 15944730714125) (lf 15944730714125)) (node (lf 1958097) (lf 1103475376321282056) (lf 1958097) (lf 1958097)) (node (lf 8121147495) (lf 972885282657959972) (lf 8121147495) (lf 8121147495)) (lf 139646433067019)) (node (node (lf 88859811084653856798556166) (lf 954863182198439990) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076798002144061571270) (lf 134704671309866) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 972886384317087812) (lf 3162383) (lf 3162383)) (lf 1053928081825824796))) (node (node (node (lf 13221798021) (lf 1080983764853276712) (lf 13221798021) (lf 13221798021)) (node (lf 3557187621) (lf 1117024657037197376) (lf 3557187621) (lf 3557187621)) (node (lf 7181475939) (lf 972867688861040652) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 954848892909928580) (lf 981879283478380588) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5704884293) (lf 8634085150467459645526) (lf 5704884293) (lf 5704884293)) (node (lf 13503584177088541573166) (lf 828753601236353050) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3489988619)) (node (node (lf 990879889489084556) (lf 1144030862041055284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 118759605190694) (lf 16577781975) (lf 16577781975)) (lf 774704900767809564)) (node (node (lf 10994466657705893576714) (lf 9371909859828724056118) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1117015867454570708) (lf 1103496271471706186) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195163) (lf 1071975472529522768) (lf 3195163) (lf 3195163)) (lf 8855446047466539712540))) (node (node (node (lf 80999653353768227677749252) (lf 981879282806980652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 1144031961552699468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 972888579582279692) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 14563942551) (lf 1144008871808630828) (lf 14563942551) (lf 14563942551)) (node (lf 127008023044291) (lf 9150593986731289870426) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723713616) (lf 972874287273082912) (lf 202317723713616) (lf 202317723713616)) (lf 119852807651339)) (node (node (lf 10625756950164884652048) (lf 123152013983796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8043744303020015894674) (lf 1103469879702585366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089087) (lf 1071957878195994672) (lf 2089087) (lf 2089087)) (lf 85767007666204)) (node (node (lf 97318390292645) (lf 6711509056) (lf 97318390292645) (lf 97318390292645)) (node (lf 999920078253867162) (lf 828755799051681800) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162411) (lf 981879282806915112)))) (node (node (node (node (lf 548899) (lf 100062269456424) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 1080981565829988416) (lf 7449468967) (lf 7449468967)) (node (lf 140202833862875) (lf 6051198665889813790732) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 5436219409) (lf 94564711399468) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956087) (lf 1144042956669141068) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076604459) (lf 855785094202769428) (lf 61030076604459) (lf 61030076604459)) (lf 3457393)) (node (node (lf 1269787) (lf 116553870213172) (lf 1269787) (lf 1269787)) (node (lf 44535388921925) (lf 1144040757645852772) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 972874287541518372) (lf 2007219) (lf 2007219)) (lf 6711410699)) (node (node (lf 55528894308389) (lf 1144050653250650164) (lf 55528894308389) (lf 55528894308389)) (node (lf 52232641470535) (lf 1103490771363348516) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 936859785516154954) (lf 3482023) (lf 3482023)) (lf 963856087936139292))) (node (node (node (lf 4630618117) (lf 6711509032) (lf 4630618117) (lf 4630618117)) (node (lf 16107577516) (lf 126450683117632) (lf 16107577516) (lf 16107577516)) (node (lf 123710025212065) (lf 7305604284502109274124) (lf 123710025212065) (lf 123710025212065)) (lf 3440973)) (node (node (lf 1220629) (lf 7896161321232462676012) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 9371981933915436531796) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 936849887629803542) (lf 16175177901) (lf 16175177901)) (lf 3219847)) (node (node (lf 2214830101) (lf 128649974612020) (lf 2214830101) (lf 2214830101)) (node (lf 1827015) (lf 1103489669972656136) (lf 1827015) (lf 1827015)) (node (lf 8523800663) (lf 972891879727824932) (lf 8523800663) (lf 8523800663)) (lf 1144031961552699403)) (node (node (lf 12215181474) (lf 100062269636662) (lf 12215181474) (lf 12215181474)) (node (lf 9076798002144061472918) (lf 134704134553680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 972891881875308612) (lf 3293455) (lf 3293455)) (lf 8855392004271011168284))) (node (node (node (lf 581639) (lf 1080987063388209192) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 1008922871206674508) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 828759097855049740) (lf 15772475619) (lf 15772475619)) (lf 3473755)) (node (node (lf 10256777031044682629126) (lf 9150566939844758159404) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042021381) (lf 1053959967663226966) (lf 55531042021381) (lf 55531042021381)) (node (lf 140203907735787) (lf 882806692369694746) (lf 140203907735787) (lf 140203907735787)) (lf 94561490010123)) (node (node (lf 2214846487) (lf 1035945568885194804) (lf 2214846487) (lf 2214846487)) (node (lf 5704933395) (lf 1103512759985618956) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 7674728331454972461094) (lf 25233924214) (lf 25233924214)) (lf 963856087935942684)) (node (node (lf 129204227498147) (lf 8855446061760190873654) (lf 129204227498147) (lf 129204227498147)) (node (lf 1558297154224275530) (lf 5460866824533992112136) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326235) (lf 1053928081826021404))) (node (node (node (lf 10470137988) (lf 1053936877918650412) (lf 10470137988) (lf 10470137988)) (node (lf 16644513974) (lf 1053962166686400588) (lf 16644513974) (lf 16644513974)) (node (lf 15504007367) (lf 7231817312605183361044) (lf 15504007367) (lf 15504007367)) (lf 3359079)) (node (node (lf 10805747849) (lf 9150638997438796218412) (lf 10805747849) (lf 10805747849)) (node (lf 5436399625) (lf 1144034160576069722) (lf 5436399625) (lf 5436399625)) (node (lf 132507192107185) (lf 972881983854592032) (lf 132507192107185) (lf 132507192107185)) (lf 128649974415371)) (node (node (lf 2617548835) (lf 1117015860944044084) (lf 2617548835) (lf 2617548835)) (node (lf 186922681647124) (lf 1103489670912180246) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563509310) (lf 972891880533131312) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1008892084880834588)) (node (node (lf 97318390243469) (lf 136347495530560) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853205) (lf 891813890416492552) (lf 14832853205) (lf 14832853205)) (lf 3178801) (lf 1116987273641295912)))) (node (node (node (node (lf 1597573) (lf 116553870213160) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 119853479051328) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070935) (lf 828743704692031500) (lf 14967070935) (lf 14967070935)) (lf 3293511)) (node (node (lf 1812127763) (lf 1116987273641459756) (lf 1812127763) (lf 1812127763)) (node (lf 4362592305) (lf 963886875201421396) (lf 4362592305) (lf 4362592305)) (node (lf 1630361895557480490) (lf 999900282278887444) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391859)) (node (node (lf 10537361555) (lf 6711410740) (lf 10537361555) (lf 10537361555)) (node (lf 1495239061920104516) (lf 9372063010803357253738) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859795) (lf 891813892295540772) (lf 1859795) (lf 1859795)) (lf 131948912050187)) (node (node (lf 11544076450) (lf 981884780365217846) (lf 11544076450) (lf 11544076450)) (node (lf 12618104422856248672326) (lf 134702523793446) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 1071971072872398928) (lf 3178761) (lf 3178761)) (lf 1035913683047809052))) (node (node (node (lf 10000343173) (lf 116554944118824) (lf 10000343173) (lf 10000343173)) (node (lf 3691405347) (lf 139646433263680) (lf 3691405347) (lf 3691405347)) (node (lf 123709622460577) (lf 828750301761896460) (lf 123709622460577) (lf 123709622460577)) (lf 3375445)) (node (node (lf 46732801122309) (lf 9150539918246993887276) (lf 46732801122309) (lf 46732801122309)) (node (lf 15235342531) (lf 8265123247394833252438) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574827) (lf 972891878788300822) (lf 69826572574827) (lf 69826572574827)) (lf 3408255)) (node (node (lf 121506840682651) (lf 963886874261880884) (lf 121506840682651) (lf 121506840682651)) (node (lf 6510223437) (lf 134704671031304) (lf 6510223437) (lf 6510223437)) (node (lf 7986667575) (lf 828759099599880230) (lf 7986667575) (lf 7986667575)) (lf 1080983764853276683)) (node (node (lf 126456052375714) (lf 7896161326730020814902) (lf 126456052375714) (lf 126456052375714)) (node (lf 14564384981) (lf 1103512763341062206) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 1071975471724216388) (lf 3277077) (lf 3277077)) (lf 9150548916650155622428))) (node (node (node (lf 9740061023700435124228) (lf 139646433263656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015777091751) (lf 1080980466318344268) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772442787) (lf 909828289194442764) (lf 15772442787) (lf 15772442787)) (lf 3375457)) (node (node (lf 14429642899) (lf 8634085127377715462188) (lf 14429642899) (lf 14429642899)) (node (lf 116561454579844) (lf 9371999949413457674326) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114734831) (lf 828752502127362080) (lf 17114734831) (lf 17114734831)) (lf 1053936877918584843)) (node (node (lf 6375596059) (lf 1144031961552699444) (lf 6375596059) (lf 6375596059)) (node (lf 14698586323) (lf 134702523645972) (lf 14698586323) (lf 14698586323)) (node (lf 16712130777) (lf 828759099868315690) (lf 16712130777) (lf 16712130777)) (lf 774704901304713244)) (node (node (lf 26941055131685) (lf 9150639002936354357302) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610379350171) (lf 7674566185375712411656) (lf 122610379350171) (lf 122610379350171)) (lf 3326241) (lf 8634112140179386712092))) (node (node (node (lf 385035) (lf 819749694476828716) (lf 385035) (lf 385035)) (node (lf 12013887643) (lf 1035951066443415628) (lf 12013887643) (lf 12013887643)) (node (lf 16040911015) (lf 828750302298767380) (lf 16040911015) (lf 16040911015)) (lf 3539303)) (node (node (lf 14563844233) (lf 100060658843700) (lf 14563844233) (lf 14563844233)) (node (lf 180325276237832) (lf 9372063002007264231514) (lf 180325276237832) (lf 180325276237832)) (node (lf 16175177905) (lf 972888580924456992) (lf 16175177905) (lf 16175177905)) (lf 100059853537291)) (node (node (lf 11476967587) (lf 131948912345140) (lf 11476967587) (lf 11476967587)) (node (lf 121510330785989) (lf 1103469879971020826) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204243271902) (lf 999903583229689918) (lf 140204243271902) (lf 140204243271902)) (lf 1080949679992504348)) (node (node (lf 1062946280693907620) (lf 1008922871206674496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832803997) (lf 999900281473581064) (lf 14832803997) (lf 14832803997)) (lf 3391797) (lf 5100699688)))) (node (node (node (node (lf 106663500726404) (lf 6711410728) (lf 106663500726404) (lf 106663500726404)) (node (lf 62126769446953) (lf 1117012562409111616) (lf 62126769446953) (lf 62126769446953)) (node (lf 1144037465621479638) (lf 7453151215494289850380) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3457353)) (node (node (lf 12013707411) (lf 981879282807177260) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047604256) (lf 9150566961834990714964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407411962059) (lf 7231862349700968775702) (lf 131407411962059) (lf 131407411962059)) (lf 3252619)) (node (node (lf 1286173) (lf 136347495432244) (lf 1286173) (lf 1286173)) (node (lf 1495239061920055308) (lf 1103466580228128776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2040053) (lf 1071957877390688292) (lf 2040053) (lf 2040053)) (lf 123151745384459)) (node (node (lf 30239724216359) (lf 1053942375476887606) (lf 30239724216359) (lf 30239724216359)) (node (lf 122610110881943) (lf 1103512761730449446) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 972885284402790462) (lf 3195149) (lf 3195149)) (lf 1144000075715313692))) (node (node (node (lf 11074117765) (lf 117654455762984) (lf 11074117765) (lf 11074117765)) (node (lf 12282388643) (lf 1144040757645852736) (lf 12282388643) (lf 12282388643)) (node (lf 1013431976446263456) (lf 7674566187574735667212) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490133)) (node (node (lf 14295408787) (lf 963864884968865836) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 8855419057754612645974) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 7453205266386399789082) (lf 69826438324327) (lf 69826438324327)) (lf 85765396856843)) (node (node (lf 121506840682637) (lf 1035944469373550644) (lf 121506840682637) (lf 121506840682637)) (node (lf 62128917192721) (lf 1103466580496564236) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 882806693175001126) (lf 16712130743) (lf 16712130743)) (lf 1144037459110920203)) (node (node (lf 26940786647049) (lf 8043744286519220420662) (lf 26940786647049) (lf 26940786647049)) (node (lf 136904298930389) (lf 134704671522884) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 972891882277961802) (lf 3277079) (lf 3277079)) (lf 9150566931048665137180))) (node (node (node (lf 352267) (lf 94562295382060) (lf 352267) (lf 352267)) (node (lf 105015642841239) (lf 117654455763020) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603336999258325028) (lf 7453340366678639755276) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490145)) (node (node (lf 12416376981) (lf 1035922479141126188) (lf 12416376981) (lf 12416376981)) (node (lf 5839052867) (lf 1008926170010091610) (lf 5839052867) (lf 5839052867)) (node (lf 17114718439) (lf 828753601639006240) (lf 17114718439) (lf 17114718439)) (lf 5100699659)) (node (node (lf 1318945) (lf 1053962166686400564) (lf 1318945) (lf 1318945)) (node (lf 14430134467) (lf 1103492969312894996) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 882806693846089776) (lf 2007277) (lf 2007277)) (lf 8633850931400998748188)) (node (node (lf 3020251149) (lf 116553870311488) (lf 3020251149) (lf 3020251149)) (node (lf 122610245066907) (lf 972867688592605192) (lf 122610245066907) (lf 122610245066907)) (lf 3309863) (lf 819749693805658152))) (node (node (node (lf 2214731789) (lf 8264961094718503436332) (lf 2214731789) (lf 2214731789)) (node (lf 11946770586) (lf 126450683117644) (lf 11946770586) (lf 11946770586)) (node (lf 9076870067985174806694) (lf 972865490374623252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)) (node (node (lf 14564139169) (lf 1008906378532012084) (lf 14564139169) (lf 14564139169)) (node (lf 58829979607107) (lf 1144037459110953056) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 7231871364596804927524) (lf 974931) (lf 974931)) (lf 1080963973643681803)) (node (node (lf 12013854883) (lf 1080990361923141684) (lf 12013854883) (lf 12013854883)) (node (lf 119311307415701) (lf 1103473178908606496) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148553160883421374) (lf 118760410644548) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 7822239228152575868956)) (node (node (lf 3288719403) (lf 1080980466318344256) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701915) (lf 7674728314962298044424) (lf 69825498701915) (lf 69825498701915)) (lf 3359031) (lf 123151745187880))))) (node (node (node (node (node (lf 286731) (lf 136347495333928) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 117654455763008) (lf 4228243499) (lf 4228243499)) (node (lf 12913288357382577635358) (lf 5534689831825006821388) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3350935)) (node (node (lf 5435957257) (lf 963864884029161516) (lf 5435957257) (lf 5435957257)) (node (lf 434205) (lf 1080990361923141708) (lf 434205) (lf 434205)) (node (lf 2031846) (lf 828753600833699860) (lf 2031846) (lf 2031846)) (lf 3375473)) (node (node (lf 972878684649324680) (lf 1116992771199516724) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14698504387) (lf 9150666047623862812768) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 7231916400593078714404) (lf 2023669) (lf 2023669)) (lf 119852807749643)) (node (node (lf 55528357404707) (lf 1144042956669141044) (lf 55528357404707) (lf 55528357404707)) (node (lf 9003002017000365523092) (lf 134704671227936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 118760544862278) (lf 3285391) (lf 3285391)) (lf 9371765730346996776988))) (node (node (node (lf 4630585349) (lf 139646432968744) (lf 4630585349) (lf 4630585349)) (node (lf 16107577516) (lf 1080987063388209216) (lf 16107577516) (lf 16107577516)) (node (lf 1585320401457250336) (lf 6272586616372495335436) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342667)) (node (node (lf 12013756563) (lf 1080958476085723180) (lf 12013756563) (lf 12013756563)) (node (lf 5570617411) (lf 1080980466318475348) (lf 5570617411) (lf 5570617411)) (node (lf 1071985919098699946) (lf 7305703369191469744150) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3473785)) (node (node (lf 1946378261) (lf 123151745384500) (lf 1946378261) (lf 1946378261)) (node (lf 1663175) (lf 1103478674856214536) (lf 1663175) (lf 1663175)) (node (lf 8121147479) (lf 8781532974780047196196) (lf 8121147479) (lf 8121147479)) (lf 1053958868151468043)) (node (node (lf 88859811120685952419553286) (lf 963870381587398710) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8191327264458147414166) (lf 1103512761998884906) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 8191246189211708604484) (lf 3211535) (lf 3211535)) (lf 1080949679992700956))) (node (node (node (lf 73735) (lf 1144034160575987752) (lf 73735) (lf 73735)) (node (lf 3557187605) (lf 1144046255204073536) (lf 3557187605) (lf 3557187605)) (node (lf 6778806339) (lf 828753600296828940) (lf 6778806339) (lf 6778806339)) (lf 3359067)) (node (node (lf 1237015) (lf 8486484153190006341676) (lf 1237015) (lf 1237015)) (node (lf 6778626117) (lf 8855446079352376918102) (lf 6778626117) (lf 6778626117)) (node (lf 13503584177088541540398) (lf 7674593216869081333786) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 4295294987)) (node (node (lf 990878240020267148) (lf 981902372551442484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839167571) (lf 1103490769752735756) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 999900283486847014) (lf 16577781943) (lf 16577781943)) (lf 85765396955164)) (node (node (lf 90068884478223274941366282) (lf 8486484158687564480566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 134704671621200) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 8781650092559614853200) (lf 3244315) (lf 3244315)) (lf 9150593952646429409308))) (node (node (node (lf 81000833945388945089052676) (lf 1008900880973856812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651826838) (lf 1008926169741606988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400242012121219142) (lf 8191264172823892541452) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457381)) (node (node (lf 12416376969) (lf 8634112148975479734316) (lf 12416376969) (lf 12416376969)) (node (lf 126458200121538) (lf 9371954915616207143002) (lf 126458200121538) (lf 126458200121538)) (node (lf 202317723713584) (lf 882806692772347936) (lf 202317723713584) (lf 202317723713584)) (lf 6711312395)) (node (node (lf 15100813469) (lf 1035951066443415604) (lf 15100813469) (lf 15100813469)) (node (lf 1744981) (lf 1103473178237517846) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 972881984928333872) (lf 69826438225983) (lf 69826438225983)) (lf 954848888547082268)) (node (node (lf 97318390292621) (lf 126450682921024) (lf 97318390292621) (lf 97318390292621)) (node (lf 999920078253801626) (lf 828759097586614280) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195179) (lf 1008900880973791272)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927976698888232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 1117010363385823296) (lf 7449600047) (lf 7449600047)) (node (lf 15101321431) (lf 6124985642184786214924) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 1204243) (lf 1035922479140831276) (lf 1204243) (lf 1204243)) (node (lf 11732417495893667069982) (lf 1117024657037197388) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630363545429098570) (lf 882806691967041556) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 117653516058676) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 44535388921869) (lf 1144042956669141092) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 8191147092427720228900) (lf 2023651) (lf 2023651)) (lf 126450682822667)) (node (node (lf 55528894341157) (lf 100060658925622) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834326425623) (lf 1103496268921569316) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 118760813297738) (lf 3514795) (lf 3514795)) (lf 981870486714056732))) (node (node (node (lf 4630683653) (lf 131948912148520) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 128649974808640) (lf 1466419) (lf 1466419)) (node (lf 123710025179345) (lf 7453178237092054122508) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 46732801122323) (lf 8043735273822407524396) (lf 46732801122323) (lf 46732801122323)) (node (lf 15235326147) (lf 9150639019429028773972) (lf 15235326147) (lf 15235326147)) (node (lf 131957302050988) (lf 118759605059606) (lf 131957302050988) (lf 131957302050988)) (lf 3416479)) (node (node (lf 2214830093) (lf 131948912148532) (lf 2214830093) (lf 2214830093)) (node (lf 1958087) (lf 1103490769484300296) (lf 1958087) (lf 1958087)) (node (lf 8523800631) (lf 999917875538673700) (lf 8523800631) (lf 8523800631)) (lf 1008926169741606923)) (node (node (lf 15436406946) (lf 1053942375476985910) (lf 15436406946) (lf 15436406946)) (node (lf 9076798001593970114710) (lf 16443441336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 8191291225207982391364) (lf 3326223) (lf 3326223)) (lf 9150539909450900865052))) (node (node (node (lf 1122313) (lf 1117015860944044072) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 116554944118860) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 972874285930905612) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 10256777044239291965446) (lf 9371927868729675431980) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14228693186) (lf 1080981565830103126) (lf 14228693186) (lf 14228693186)) (node (lf 16175194347) (lf 891813891624452122) (lf 16175194347) (lf 16175194347)) (lf 94562295316491)) (node (node (lf 4228128799) (lf 1053959967663112244) (lf 4228128799) (lf 4228128799)) (node (lf 6107619411) (lf 1103469879568367636) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 972885282792177702) (lf 25233924214) (lf 25233924214)) (lf 1008892084880736284)) (node (node (lf 15772000427) (lf 1035927976699265078) (lf 15772000427) (lf 15772000427)) (node (lf 1558297154224275482) (lf 828743704423596040) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785) (lf 1080949679992897564))) (node (node (node (lf 11543879812) (lf 1080958476085526572) (lf 11543879812) (lf 11543879812)) (node (lf 12819259563) (lf 1117012562409111628) (lf 12819259563) (lf 12819259563)) (node (lf 15504007335) (lf 7305604288900155785236) (lf 15504007335) (lf 15504007335)) (lf 3408231)) (node (node (lf 12416458901) (lf 9371999926323713490988) (lf 12416458901) (lf 12416458901)) (node (lf 5436383241) (lf 8634112174264247173210) (lf 5436383241) (lf 5436383241)) (node (lf 16175194321) (lf 972885282389524512) (lf 16175194321) (lf 16175194321)) (lf 131948911951883)) (node (node (lf 2885984291) (lf 1144037459110920244) (lf 2885984291) (lf 2885984291)) (node (lf 1531270608053633044) (lf 1103490770423824406) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884026638398) (lf 882809992917844030) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 85768618278940)) (node (node (lf 130304007577765) (lf 139646433067072) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832853149) (lf 909828288926007304) (lf 14832853149) (lf 14832853149)) (lf 3211569) (lf 1144008871808172072)))) (node (node (node (node (lf 1335443) (lf 117653516058664) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 1035947767908483136) (lf 35737416605737) (lf 35737416605737)) (node (lf 140202699612375) (lf 7010429357724455305228) (lf 140202699612375) (lf 140202699612375)) (lf 3342663)) (node (node (lf 3422773267) (lf 1144008871808335916) (lf 3422773267) (lf 3422773267)) (node (lf 4362592289) (lf 8634040113371674230868) (lf 4362592289) (lf 4362592289)) (node (lf 13355938164155175485482) (lf 1071957876316946452) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424627)) (node (node (lf 120407060603027) (lf 126450682822708) (lf 120407060603027) (lf 120407060603027)) (node (lf 12248998395249496195084) (lf 1103458883646619656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859763) (lf 936849888569327652) (lf 1859763) (lf 1859763)) (lf 136347495432203)) (node (node (lf 11074289796) (lf 1008906378532094006) (lf 11074289796) (lf 11074289796)) (node (lf 12618104422856248672278) (lf 1103489671985922086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 122060287705182) (lf 3211529) (lf 3211529)) (lf 1053928081825726492))) (node (node (node (lf 11074084997) (lf 1035944469373550632) (lf 11074084997) (lf 11074084997)) (node (lf 3691405331) (lf 1053968763756265536) (lf 3691405331) (lf 3691405331)) (node (lf 1013431976714764496) (lf 7231844329804901122060) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829)) (node (node (lf 10182836931262867980292) (lf 9371900847131911159852) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 14161633475) (lf 981902373222563926) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929839) (lf 828750302701420570) (lf 62129856929839) (lf 62129856929839)) (lf 3441023)) (node (node (lf 86322065875085) (lf 981901273039798324) (lf 86322065875085) (lf 86322065875085)) (node (lf 7583965261) (lf 1103503963624030216) (lf 7583965261) (lf 7583965261)) (node (lf 17114800375) (lf 7305703377987562766374) (lf 17114800375) (lf 17114800375)) (lf 1144034160575987723)) (node (node (lf 26940786663461) (lf 954863183272247350) (lf 26940786663461) (lf 26940786663461)) (node (lf 136904298930391) (lf 1103490773510832196) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162391) (lf 972891882009526342) (lf 3162391) (lf 3162391)) (lf 9371909845535072895004))) (node (node (node (lf 1122436) (lf 1144040757645852712) (lf 1122436) (lf 1122436)) (node (lf 105015777091735) (lf 1117009263874179148) (lf 105015777091735) (lf 105015777091735)) (node (lf 1053968771877191842) (lf 936849886958714892) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3408225)) (node (node (lf 14429905047) (lf 8855446056262632734764) (lf 14429905047) (lf 14429905047)) (node (lf 116561454579844) (lf 9150666042126304673878) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203773485287) (lf 7231862355198526914592) (lf 140203773485287) (lf 140203773485287)) (lf 1080958476085461003)) (node (node (lf 4228112407) (lf 1008926169741606964) (lf 4228112407) (lf 4228112407)) (node (lf 14295916739) (lf 1103486372243030036) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 936849888971980842) (lf 16712130745) (lf 16712130745)) (lf 774704902110019612)) (node (node (lf 26941055131661) (lf 9150666024534118629430) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510733439179) (lf 972865489569316872) (lf 121510733439179) (lf 121510733439179)) (lf 3162407) (lf 9150638988642703196188))) (node (node (node (lf 385031) (lf 819749695282135084) (lf 385031) (lf 385031)) (node (lf 12752142506) (lf 1080987063388209228) (lf 12752142506) (lf 12752142506)) (node (lf 16577781959) (lf 7231844334202947633172) (lf 16577781959) (lf 16577781959)) (lf 3359083)) (node (node (lf 14564139157) (lf 954863182198259764) (lf 14564139157) (lf 14564139157)) (node (lf 180325276221448) (lf 1035951066443448416) (lf 180325276221448) (lf 180325276221448)) (node (lf 16174948529) (lf 972891879459389472) (lf 16174948529) (lf 16174948529)) (lf 100060658843659)) (node (node (lf 12013838499) (lf 136347495727156) (lf 12013838499) (lf 12013838499)) (node (lf 121510330785941) (lf 1103473178505953306) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204243271870) (lf 891820490707484740) (lf 140204243271870) (lf 140204243271870)) (lf 1116978477548339228)) (node (node (lf 1062946280693907596) (lf 116554944118848) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008927827197329564) (lf 1071957875511640072) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3473717) (lf 116553870114856)))) (node (node (node (node (lf 1089541) (lf 126450682822696) (lf 1089541) (lf 1089541)) (node (lf 91880723694654925561987088) (lf 1144034160575987776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 14161191059) (lf 1008900880974053420) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 1008922871475208276) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690250) (lf 7305649325995941199894) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3375481)) (node (node (lf 18143888236565) (lf 139646432968756) (lf 18143888236565) (lf 18143888236565)) (node (lf 1712331) (lf 1103469878763061256) (lf 1712331) (lf 1712331)) (node (lf 2007253) (lf 7674701308757696561188) (lf 2007253) (lf 2007253)) (lf 6711509003)) (node (node (lf 56628540153895) (lf 1080963973643763766) (lf 56628540153895) (lf 56628540153895)) (node (lf 135804250415303) (lf 1103489672254357546) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 972886383914434622) (lf 3244301) (lf 3244301)) (lf 981870486714155036))) (node (node (node (lf 13221601413) (lf 1035945568885194792) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 1080992560946430016) (lf 12282388627) (lf 12282388627)) (node (lf 1013430876934635680) (lf 972865489837752332) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359063)) (node (node (lf 10537312389) (lf 8634040091381441675308) (lf 10537312389) (lf 10537312389)) (node (lf 6778560579) (lf 9150566962934502342742) (lf 6778560579) (lf 6778560579)) (node (lf 69826438291503) (lf 7674566195271317061658) (lf 69826438291503) (lf 69826438291503)) (lf 85766202163211)) (node (node (lf 121506572181645) (lf 1053958868151468084) (lf 121506572181645) (lf 121506572181645)) (node (lf 12396716473473078755344) (lf 1103469879031496716) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114783975) (lf 891813892429758502) (lf 17114783975) (lf 17114783975)) (lf 131948912345099)) (node (node (lf 1333091880732508196) (lf 8265105215404137693238) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101272277) (lf 1103512763743715396) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 8191291228506517274698) (lf 3293463) (lf 3293463)) (lf 9371927859933582409756))) (node (node (node (lf 614411) (lf 94563100688428) (lf 614411) (lf 614411)) (node (lf 7010591510958326464662) (lf 1053959967663112268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603336999258325028) (lf 972885281047347212) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 14563860629) (lf 1053936877919043628) (lf 14563860629) (lf 14563860629)) (node (lf 6912925767) (lf 8486511200076538052698) (lf 6912925767) (lf 6912925767)) (node (lf 1144046262788374758) (lf 7674593220167616217120) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 116553870114823)) (node (node (lf 53330676293661) (lf 1080983764853276724) (lf 53330676293661) (lf 53330676293661)) (node (lf 14430134419) (lf 1103496267847827476) (lf 14430134419) (lf 14430134419)) (node (lf 2007261) (lf 891813893100847152) (lf 2007261) (lf 2007261)) (lf 9150359765465805717532)) (node (node (lf 3288703013) (lf 117653516156992) (lf 3288703013) (lf 3288703013)) (node (lf 122610245001371) (lf 828753600028393480) (lf 122610245001371) (lf 122610245001371)) (lf 3408169) (lf 94562295316520))) (node (node (node (lf 3288473613) (lf 819749696892747820) (lf 3288473613) (lf 3288473613)) (node (lf 532533) (lf 128649974808652) (lf 532533) (lf 532533)) (node (lf 16712081639) (lf 828752501322055700) (lf 16712081639) (lf 16712081639)) (lf 3506539)) (node (node (lf 14564139145) (lf 100062269456436) (lf 14564139145) (lf 14564139145)) (node (lf 12175256454401242972170) (lf 8855473106447699329120) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 811091) (lf 972868789983297572) (lf 811091) (lf 811091)) (lf 5100797963)) (node (node (lf 15235080355) (lf 1117019159478976564) (lf 15235080355) (lf 15235080355)) (node (lf 121510330671253) (lf 1103475377931894816) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 999906881764573252) (lf 3162371) (lf 3162371)) (lf 7896026204447548293148)) (node (node (lf 3288719399) (lf 1117009263874179136) (lf 3288719399) (lf 3288719399)) (node (lf 69825498701911) (lf 972885280778911752) (lf 69825498701911) (lf 69825498701911)) (lf 3408183) (lf 6711312424))))))
set_option maxRecDepth 524288 in
private def p27044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc03643dd87ba3742757c0651d26059272bc299029e395a756c157049e032a755c45508a53aa622b851a9d4f147c2b14ea587ea158a15ac2b50566146a751c6650c960f32750c4d50ae93a7e022817782ee065a74ec16d1cd6175c0d14e9b895213342514e99841216a274bc293047609f204cc09901b13a560b280671d2716742e84e91816e3a3e2d9859e9d1b13842424e8b8626019a2edc0cd0bb606a2744c4f30ac53a1e00d82d29d0314742b14e718066015a737c39101a138ee2d28e3a8b6b16d40074e498a8215d22b9c5730525390e32285048d67191c1e646af812a052c2cd85c3021d166603285990b3d1ab615482d28d570aa416a42af855e0072352c13d0ac51a7615782ad0a351a6e2a084110ae916662cc80548d331974211426786920b141b5425f84be144c133469780b23922340c0590d01066602581988d27012c72142238402088a347c05f1cdd1a160a68e808cfb01647384055808e0152087c05b021d068e02581a280d3016403441c780ba071a088c05b0221044e02d811280cb0164032430180be0c02170c04d05c106a602581a8834b012c0d241a78096069a068c04901a1033602480cc819f012406740cb8092032a17fc05f05fd0c0e02f830280cf0164033467186720c520e4c05d03910c1602f83048ccb1a9434b465f8d4a19c2321c6a50c85186e352861a8c031a9430045e18d4a1782315c6a50cc91886357862a8b071a742c145b38d3a16ca2d2c6ab0b4915fe355857e8c1b1aac31045fb8c1a17ea2f1c60d0bc5197632f865c8c9f197c32746458cbe191231ec65f0c7918c632f86308c3f197c30f46778d1e19f2339c68f0ce518be347862e8c3b1a3c30e46678d1e199a2c2c6b30b0919b635986768ca71acc33646078c0e1a12328c6070ca518ce30386328473194411c46838ca21a0a2c0c6ad0b01141634d85048be71a6428245858d26141211cc5f30471003e2c2800e8b07160c00745818b02003a2bfc57f001d395e04180471cad390604a80491c81389e29d8e268707147c1c143898a3e0e221c2c51f07090e0628f8380870f147c1c3455b8a3a156a72bce5700a9114e229801c9d0b0d6c1f44e83895607da302c6510c09189e30386268b871aac2e14e818122032a73fc18d1bb939f600d82d69cf705cc0cb45ab865a11f203cc5ab00f1394e00980568d03394c03445b58d0216d273cc475035d39de2e2860e9cdf0a947374e7595e22b841ff8aba9c87390c03c4e738c1e188e35686229c8b01e472280cc9ce3008403445af8b5e01e2737c48d060916962d28078833306640d246958d5e1a542824e6d89ee08aa735c0470372009402a45f18b3217c2111c2990445390e72181a69c7b003c03c8e3d0b0117ae32885ea9cd305d40fb46178c0e185a733c4f10455394e7298078832705d40c945a78b4e01e272bce5702c539961a783fb079d398e1a4836a838b01740e24e6183da08922c7c58f0c79397e35a86498d5e192272ec4251bde1542351c6a50d4516b62d680788c6f1abc31b4e5b8a5a0ffc2b646b18d661ac470f45e58d56179272cc87304fe225a2ecc69d0bb1395e2e985998d3a1662718c04900f23914068459d8d5a1672110ce31044139566ea86608bbb14142ee86608bcf1ab42f34e439c861762727c04b1c9d394e2d286ab0b35394603f81e10441162e30b80790b1616ba2d4c5a900f1184634e86109c9f05c40d24e4d854a0e441704e4b806e015a724c065043e17be2ce86ad0bdd391e72280788b0f161c03c45bb8d3a16ea722c5bb1c871a742d445878b0e16aa71bc4bd10d516de35585b69c5f015403c8e2f0b29379e12a81ac8b931a042e445bd9bce087a2c3c5870b7a032a2ebce370bad39060a980ca9c7f1aac2eb45c58d5a171271ec6ad0b4d38ee2e781649c7302240b180791c5e173a2edc5bd0d02176a71bc6ab0b2938d62e885b18d5a16c22eec6b30d2516262c485dc9c671ad433cc6af0cf106662ee80790b1216b20cac19500260662718c0790bda38be35585a49c5b05cc0d6468d8d72139c2c6c58d0d1938ae01c80569baf148c6eb4e2989a215da301c33b1be516462c886029c4f147c1d9855a9c4b05f40bf851a9c4718f42a8858f8b1e1aa22c9c5930d613886292854c9c3f148c2b645f58d5e17d22c9c5930d3e154270ec53105be0e5270dc5230aa1386610e84e69c2f14bc2b645fd8d6617f270ac4230c6e1abc32b4e1382ba03040a14e11869e0f3a707c51f06a60ed41fa80c1070538364468e0b84fe21a2704c34906d9381e118819f04a11a5e34b85048c731a9431c4e058a6e15da701c6350c8f1acc3234e018a0a192c35286969bff0e5431a863f8d6618fa6fec27904f609040e84dfb8a3637e600b801908ad37de2b484e51beb1ac435986869be715346f8c4231bdf1a8c35286589bdb0d1c1b54deb802200641684c5f98be07846b4417782ee05d413e4de984fa05d40e84de78bae1aac2f646138c26379634085bc9bc711b423b851a82f305dc0bc851a875b147429b855a874f0eb428883a69bc310cc2b14ddf85f6124a6eec54f08b6376e35086638d5e198a6ecc2fb07a5375e2a7856b0d3e375635986b09ba71444285826b0786156a6e8c0a90235373e29485509b9b0d5c1ac801c9b970fec1a783cc9b930cd46e441bf833e06fa6e4c2df05e1) (q (ReplayFast.packedGroup 6 0x126c685505983163cda0e0c18b03823cdc33185dea0af005c0088196a0ab05cc0d8505389d63d542a950518a320992085c0990215413e02080c499830b2c7ad4c3f850e0a244384c33986630fc6604de987e20e0a2ccc27d03ca37a2010c0210b3141362308fa909cd064e0f28192a0970d541f2468181021a02824c51b0d3a114400e503f8a4640fa17fc2a3061a0bfa3adc17b03a1166603d85988e8b1d148248755031a1d6a824c18903161dba3a2c7450ea2063c3a3504787e64082822c1cf03e9410e25c856b0d6e180432f82510a0211a2820c05b012a054c71e4fd38a4a110c7e9854e834b11940d2503f8b2615a274ac0291d293fb60b68fec87bf0f7c08d503d875e0f12302c14d01123912147c5bf0c0a0a3a81dc02902563a4e03e8e92986704ac08f8c32a0731974214503782b20e4406642d186ce0b42773c3950c8a3b9a74ac12b1d2932ee014807d197540d60f08068a0671a9c2a9503182da068a817c4b908cd40b625c828d1ec540ae80a82f0a053149c2a850278b2a0152812c2ef176d408e0b881989c9f08147274e9d83723a72358c6b11c35408625685629fdb06dc7f6501f8c3a0bda80ec51f05a9406e08c8feaa03306e468b50178a9a161434f50158c3e1aa2809d013037206f46a984f71a71404e67f8d2d037613dc68650119be2154a747c37d05a932ee0958e8e9873404465d812518714046095811f1859403e2a9858f8b1e37b2806c5230ad1162e2c582e0a0170fb42b14e8f80ce3a3c05c5009a00a2fb2803c44308b1401617682ef1aed40061189000a00706dc0dc8be8a003110c79b85330bb93ffe2b686998d321aea7fec3ef0232050a7fdc28b1c093fe60f282249fef0fbc2b14ff5837606e46824ff385d635ea7f8c2df059235da7f7cfbd1dd9390e2988e431c390a3e0a7828e9fdb07fc0cc4feb847609e27f4c16d034b08340d24fe787ea0e027f2c5430aed3f8e71281ac9fc30c0426186830c493f7e1e581129fbb01240ac85ac9fb70ae428d4fd98c0e130a7ebc99f04fe24127eac6770c993f4e350866308b113462688fd18a7e15d27e7c3530a92146a7e6c35705a53f2e280824a9f930b247e3c44508b13f161f9843a9f870b1c22c4fc187fa3f0427f84fd091e38cc2b44fc187fa3cf47d94fbf831a092c2fb85f90cce18f422d84ff06d93ef61648f0e86d313fc1b4845e9f771a242754fb98886116418a8fb78c6219a27dac4451e373c6c2474fb387fa0f327d8c3bf1e253ebe5ef8d3d05d634fa7d6cd331a8212346a44fab830a116a7d4c62b0d153e9e1e0855a9ab7329469a824f1ab538a629f8e289f4b07846244fa3831611827d0c3ef02893e7e19b84e49f3b0cd41628dae9f370edc7ba4f999baa15aa7cbc2cb1f2b14147c9c63d06d53e4617d8dca98eb12c42b54c6b98ea31ac0908c149f1f14a46ee4f8d8cce17da7c5c56103ed3e261f883b11df53e1e26386830b593e16222845a9f070bec1e64f8185f612527bfc35507d13df620884389ef70ff41e74f7987e63dde0b381449eeb14ec2ad4f738256047c6184f718cca1ada7b7c4cd09f13db629d83bb0ab530fe0928c3e9ed705ec0d74f69807e01ba41ac835058e20a27b3c1810306146a7b2cdcb07f6192432b842483fb01740fe85ac9ce705cc0d74dc1854a0b8473983048aff012c0b6857e99df36cc2108cee99eb37042108cf49ec714ac2b54f6189ee08b2358c6b10d3d3d7e1a483ce9ebb376c2a74ee186b63b827adc44508bd3d6617d8da89eaf139c7aac58d0d4d3d4e72f83ce9ea3008418780669e9f054c04a810e9e9b0ea419683aa9e97021c72241c9891a0722722c0491c893d2602281969e8f011400e4f45889e151c28d4f4383fa05bc0ea81c69ca7394c0d74e4781420362067c14d1c8e033a7a0c4911e7f0a2c0e182769e7b193c35d864d0cee12d424784fb0ad109c61388e969e7708ec13b4f398972139a79bc44308b53cd61a3836c9e67194c3304f2d868e3cb2798c4430cc6116a797c3ff1cb6109432e86ba9e5b396c1b68f2b8c721ada794c3c307e610e2793c3f10ac53c961f883809e4712d42b54f2187e63a0278fc4a90ac53c7625684849e37116478cc62b0cf50b662558562859f0b3c00a82d89e2f16342754f158c5e0c6a789c3ed06aa0e0a788c6a11c353c3e31b866308b213fc1b54f0d85960c6a785c355070d3c2608c81469e0f188432b4f0581ae15241d74f038a92098a778cef109253c061a983849dff0fe42b44efd8c720daa77dc35307053be61fc8e1e9def152406b82629deb073c13e4493896a124a779c50d0ac53bc633686289ddf18dc1ff8eed8cae108a775c54901ae0ed41d44ee987fa0f42773c6a90aa13b9635085509dc70fbc770c11907c93b7e1aa83e29dbb141c2b14edb81820e0a76cc67f0c620cdc18c4ed7839e1282387c1cf04ed1ba6374827f0e1d3b56317864c9da7017c02c8ecc9da3017c02e8ec29d9f1a8c33d4ecd86720c62765c57104f13b267328ec78c963b1635185509d87111424a4ec186920f4a75fc5410af9185602586150c2216242d4800703493af602f85a49d27058c74980649d7700fc03646138082065a307c59d0c1d034602483911c9a184c0684eb98052012403e8eb70d0a16dc2cd4eb782560192147c20105320a3a75ac44d093d3ace302828e9d63) (ReplayFast.packedGroup 6 0xa143ae5171851221b28b7c285112145b6140886ca2d70894085516985060a1c8adc28910b9453e00b81d0826304c48a78e8107b609ec13e823b217a0a4a8a7d14f225e42128a7d12f20f644bc8ad8efd09a20be48b4914f0f361d8c3ca877b0892149411885510d4219e434a848f068e12c4724878ca29f44bc8ad916909a209fc8a78776a2d3456c2688283050e459e48e8915121644e448b5165863e10da8b1c4bd122d4586281836ea2bf1e443b6c27f0ed945761438912a2b744bc83d912f224e44bc8af915d0ede1de48ad8764a2bf0a0c143891f122a456c485515d84fe1e4c3ce878922b711148acc2cb22af11646ed8e1aa2ab18f41b851538a4e28428a8ccc11f6e0c6a8a7c76f0eca44e43b8514d9e1e3c428a5c2870f5d452613f8794a28f1d94141890aa28b0fac2b1410b863e042a8a1c3351f710da62a886a10cc618dc1b4836a8263070c89782f90262134489b913f210a09fc14387930f121e5489c879aa2833f4c51b513fa10a41ec8448ec30cf6422c3158283227b3f1c165890aa27724b44bd913985963f4a89bc537065615d277ec29107af150c2bc4131a25e421409881c3225e0be483d827f050e1e4c3c48ec30cf618ac660818d0e9104c60e18327225e0be484281311d020f5c77e91358a7643a61dd83a4a16f0b2c6f64efda0f642dc141890b122a3bf448750b78eca1dbc3b48efd85963b0c1a38efca1171d943b782cb216d04c617c912f03864214845890b122a1d8c48c82cb1d8619ec33f86390c620dc4098831aa11743a483d8c970506148c3b2876f0596422a899c23b1e8943b68768986a263146413c512f87de426e08c909aa25b046c74b512b81fa09926ddc4bd1b7544a620183cca24f43ac874512587f6180a891c3ff156d448633d862b1f8d380650e8a3b1452283c4d083491c013bb63248eeca23f09fc50a511d84fe286a88dc10d0289446613f8a34a22f09fc51951158462092a889c27f1449444613f8a42a21f09fc520510d84fe27da881c3492205442e13f89f2a21309fc50e510784fe2862882c52f051a15aa881c5510d4218dc324836d1d8202b40868146a20313ec2a650ff8c9e1aec2b450fd8a760e9287dc63d0cd143e67ea83d2a1ef14fc23e50f58ee20a0c48b50f3a1021daa84bd0970d6d43c628a850f074943be050811aa1db0a344814e019b9608c42248e009c07372c7018f34a1d70a1c13f879aa1d31ddc141891ca197432c3ba50e7852609e23d6c2870f5943963518552a1c71a842a950e1a18a325a86fc28b021a09e286ec27f13f5436e1178278a1b319e486bc68909c943562ac8bd29b77100c6dd50d38a5612e42b450d1888a1b12867c18d1e6d433679b84e7036e11a2840c283122141ee83d9080a18f0a1c86350cb850e432613f87989b770b7c6dd50c784fe1e3a862c28704fe1e72861c4b5097a25f2860c3491f653b1e1a48fb30a463b1a85fc36b072a0ba421150bd8a6e3a8224ac445092a3f221d7c0d5075d42e61a490b91d8142ee4ae8969130e0d247d990b99c060daa85bc445092a116285acedd1d4142ce78786a0a1630a1c3c950af850e1dea7b2ca151eca281a856c3fd0d6119563238654a15700540cb50a98c8e3b02085c32b09f1042608581089bdf10a46f78552892b3c6424a50a7889212f424b50a587fe1092851c6430729428670d854d0a4e255284fc2c91bd9427631e86a91c41426e1f2850b0ac5426625a8dd68b27164c72d47758eea0a0c48d4c978ef20a0c48f4c8d991a325c2b38c94a12f1a8c70d509589723d8a848d09121270a1c13f8790a1231db41418912819f0124067508f850e1ed2767cecf1c4142362918ddca1173b9431b867906d613fc24a5089922a421e141876ea10b420c143827f0f15420e3b38283121942063b98283123141fe29b8578a0fb05d40cb4efd9dfa19ea83dc27f050e1e5a83cc3c520ef09b45d75045808a0b4a757c07d1d5d1a5e03f86969d2b01f474a502f8a5640ba7dcc2c71f7103460ac80d0a06b12ac8224fdf805640d27e0c4b51f8105560aa8fde9f9f147c7e74f2982ce3ca2745c0811d153ade0148eb6a0eb081c0e242238112088a726c04d1c9941c61f79070a0cb0fb48324193808a064a770c28d1c2d3b661f78ee08d0b0124342467d80f619f236bc4ad09521b24038806f20de005418546c9a0e601ba24dc49b1db21b2425484ab0dad41ce00981d08dab15842ba857b0a2209cc1f246c989363b6436a86c920c51cc602d805f00ba191c3368ed1092a1cc427f83d2a0e304641f3506f8ac2418608c83e50a3209f2364c6c900be016425690610e7d1b5614286d4a0db03041c346d58e8212b436a506b8672108a76cc49b1db212ac831c27f050a1b3a76cced904fe1c4a395c05f0e56372c3994ed984fe1b2402f805900ba418c76c8494a0cb04648255063888a1c32364c6c90e3d1b5e14286d68d930a1436884ab0e423b44222867b0c561b14364426184760982362c18d08b5126e83286ef09361b1402f80590956418a362c6cd04321b12834c52720cf3b1c6e5506580be016425490638dda1b7437390619da2417e33f86311a030b1c18d449b8d8a340424d86eca0bb0b1c230505b896a139a680cd010cf618ac37386dd1a1711147e14d019da21b9a24dc05f00ba12a4255822d0d9a1b9c0ca818b1a02))) (q (q (ReplayFast.packedGroup 6 0x2372519c92512ae450c4ad48ef922e0a04435476788fe12b417c840508fe0be48da8495850a125224bc063001e12b417c849711d623b43b3897321760b2c496449780c6003c256832b061645f42ae801b03a20ae415b8327092e11f6899829304ee144c017c1ad08f9003e477802f0a3a003c2b183f320f523be031800f005e0c9c17c830b063e005415b82ab08fe015c4778a3315de0b2457c840307fa44d45624af99b5e369c1768c0095df2be453f83fd1f392ba619a8dae94fb25cc4b4892d228625ea519caeb15c229b48a18aee91df2c3c5828a8d22862c42398d18910d900be0078731063e00bc83d47678ece0a1446a48ed91920a144ae48eb930e0a1447747679d8e0a14476473180c6003c17c87310ece441c88987310ece3b1c887476792ba261476389688e6344444c3449591b623ac8a188aa83bb0d2422484bd0a5645e43b3867b0d6a19948b8856a801f003c28e81dd00c60be42b1830b00321cc41f9908b0262070c24a87d584fe1e4a398c2f906160c7c19582ab08fe078c39887d5088a28cc165827f08b21984334866d0c6245e418a8335144528ce8e18a33218229a613f89e29467192c3158fc88fab1f5451991392182193433b827f22f228b2519cadd1b622ba23eaca6914e629f41fe852b0ece1ad48e2473184fe27bc5158a35228628f20f1c4050e16078c3308fc883c7191c33681e28e172594494895912e20ff419a84bd1b8d10164b789791266450c4c0400f801e45aa087c27f236102be140879a805f059c7e2400f83ba018c3ea802f05f20c2c14f800f22120d2413f8a33236627b2007d1190692148c13f8e1b1d8a1a8434f864b0c6e1cc41e68ec106da101405a80af048e043c34a85c908961114385800e805f1f540ee806305f200bc4bb896112620d248d9402f805e41ba845c1310386422a017c3491c361a8431b864906da0dac1e68ec1012600bc202810f0b8e16cc05b506f92b21114837449785f2472424b9109238e456224bc2f92392125c89682850a46234c788876788920d2432486790d2a3b043b390a6892f3b1c14285231112231c22484bd0aa21a8434f86791baa125c882856b038621ec79dc28b1e7547268d191a921820ff4763864f12fe1aec8e251a9a352244a8e3d0c107fa193c35d91c504fe28ea8e2c4bd0a5615a26d8c4bd058a0cd46d851c384fe27828e0cecf22f146fe13f89ee919b0a1446651bd8462405a8ddc2cb1e1d46e61a484450a4643041fe864b0c9a193c33286770d7608bc7618f3f1c3d46de2228e1b0d42198c33c845b03b23b0a8dac28511c946ce165914fa29e18ec1b551b1850a22528d7c27f235b0a1444451ab850221c28d4c28110cd468e4889197850221928bed17722f709fc1428896a2ef21cc140891ea2e30a2c1178276a2b309fc514513984fe2882896c27f1425446688f844504fe45644f0506fa2b224923eac06320de0be43ea50f384fe28aa3ead11904fe287c4f783490fa941be03182f912f2258c1a489330fab0b2c1b5863b0cce18bc33b8cc106363b0c0c28061038607e20eec1dd023a41ea3e6c51321cd1d9e0e1876683bb0a1c0ee47a58a76146a3b3c10d0ebb08bc13e41dd80c6077408e82f90616006400a82ab00da03143ae81c302611d7608e8ec30cfe43cc141864f1d82242c093812905963062098c11b0261078e8bc895b2182259a0eec11d211104c6896827a80c704c403181dd0daa42120eec1dd026212b48d1806303c612b48bb41e3850e077609884ad2346018c43082890ecd018e09884ad05f2077426890bd0daa078c03182870f9a1e943eb91390fa9018e031877283c704c40ee90bd0eba078c14291708dab41bc19586d4a2e312b48b8827f112945c626884ad22e209fc4419139111d45c6256827f1119078e85e84d1095a0be48a881e3050224720f1d17122f60a040f187631d86070c837517b8eca45fc83786a10386465a8b8c281122945468be88709e37070c761475d82620a1c25686c883bb04c425691a303ba1d74256917083bb077414281dd026212b48d18f1b22a145568aa8668a2a304c4256917a86d30b2c12483689e370a1c0ee4e37831a1fba0eec131095a468c17c8e371e3646a416581e31d8607740ec915083c70b2c0f151a985121d928d3c281121538de71b8130a34b0ffc2b451a38ac206048374f1b85121dba71bc4ad05f221a442f8873088a0b2c71b82cb08fe455c4384e37895a21a42228e371e354686329869ea33f110c8cec5251bb9466e11885330b0934de0cf82df1a6d46662928900a32f19e476150bf8cba191431e852d068e0ffc85f51958476151c13243e187c2146a8c9c89523230a1448e518f91da0a144c2518d84fe1dba8c5c285111946261408918a30f1d6c1305185a1da24628b1d163123d38de71b8872a30714dc2ba4757850a1d5a3aac75505021d8a8a7c6671f8d018e496886d12e625ec16580630886453c18d51819f6e3f1a8bfce21125545f6434885f227221aa459c8b3050a24fa8bdc27f0ead41861f79060a2e30a1c8b84fdb856e3f6a8bcc449097a123a8adc47f10d5453e31690738c561162364c28322b506068a790730d921d6c08c8145060e00741f281471bfa060428880db01de09941495177850a1d628bac27f22e70a1444241e38cf619fc31586311982078c18d475d8ee6) (ReplayFast.packedGroup 6 0x231c17c827f050e1e54789878c880b4314202470b91a61c2c561910f03ba0a1c3e548d39c86101224ace01001e11f418582b705560c7c195851f0ac612b415c832708fe35d476790bd05f22bbc24a8405118f440c51983fd03ba2ba44954495892a234c6dd88c707fa0a144518ae9858e2ba2463c285118d36ee0ee83fd07fe0a1445c48d39b760a144694dbb850a441a577cdf11c862b0c88781dd15dd2b0e5618af71b762b72721caed15a22c344e98afd07f60d3c22482311c85443e1fe91229c03003c23e83c11c01441e78988baa207259c78989489be325e44b289711be2252a87ec26b04c143a61468e5aa1bf063c0c687e69d9f0ecc87e4df187fe077223ec00f1be211f417c90df09a23b3c498896d12fe450c4bb50df83c60c2c15c82b700360cac23e8327001e147c17c8ecf12c225b44c683fd03ba25fc899802f12ee241c289854512a6372c326864f0cee1aec7618f3f1c2d3b3e0f1830b05560adc007906d1d9d43768d5891c9393272450e828d15e942ee2a384510a353b3e23e90ea992f063c0c687ec8f9b100c1fe8ac888fb078c007847d0f9a134475085130a8237c418580190a3e0be464b84451d9e0fd42b184ad11de388435091a90cc6192433c845b1d8607644328dcb10c53b3e17c811b04fa070c7618ecf21e9325e15582b720da42223e6c47d03c60c2c15582b7001e147c836830b05720adc00c801b06560c9c17c811b192e470487a91330f9a00ba836c3f520d942d63ad8276a14f074413e508b831a1fa223ec1e3001e0a1c23e8df11d42150429082f921160fd485a84ad04fe154435082850c92222c4448dcb110d422e17c827f0f221e3c833878c88fb078c18582b9056e0cac193800f0a3e0be4845844504fe429c29191c11dca111400d851f0cf23b0c0e1847d0cc63f0c4f350a7a14e1484294851b0476268a853ce7f104d422e143800f0a3e1f541fa827f2042462a837c3350845405e142888e9f9f063c3f24fc584763f3a7cec28b04f537c61f88df09f27415c0984f658a2e09da789c52d088a12f48bc82df0cf6197c2334ec783162022724ce7f0fb9380e1638af89c030fb41aa83811e260aac02182d29b63062442446c983161ff20f1cdb1001e41940f18db1001e41943644df1863e0efc21b4dc78a8e41226d8c00f0a3e12b48054da7808a01041c34c0187fa192c35b8ee900c7437c70f400f801e018c86e893e91bf12f48bc8e331ec5018e03188df217a0c2c15b82b91aea0a4c193847f0036003c17c8c0103a209dc28986d722ea24dc4a2893d126a100c0ee4c0188fe42f428e82f9095a158c6008da707e642126d3c27f13ba27e44fb914313e935d628e823b0a7a146a600c9451276248449e9179058e448245ac285116929f61a788ac91bf003c46f8a7d180227fc0078efd132208c426889f90892018c29489f31d4215044f8834f202d29f600788df14fa300450089ff0a46111473f8814980309fc46f4b11831a2e22587cdf11c352be67ae8fc694fb003c88688df801e250c46f8a7d1276003c268893d0892018c49b82f91c421a8433c8ec3091e070c25885750d36144c49a834f1242388435086491bb2043413e4a7d801e24ec222800f128a250c49082c722ad237e007894300c624dc17c893911be134449e84491c421a8432486791b96123c49a84b11c91237e007893900c624dc4a283fd05f2077446f893c91cf0a0443048df80c6003c49b894507fa0c2c490831f056e237c11d8f45066a2f2246fc945121a23dc149828d04da35d20eed1791c664712007c00f217a0772466c27f0e6107760ee800f09a223345208a2f13d20b2c8a048cd801e13440ee827f12e644ec4c241dd801e42f40ee47678592453a2bdcf930cd1077603181dd001e0c2c00d8019002a1d9c03781d10af51e6e1a38abe8af73a84290851305f223343cd85610af51e6e3cd81e2919b3a8428984d105f2454413e810d0502245448888df12151e6e1f990b48ecf003c031830b1d421484283851303ba006417c84ad0ac60fcc08d827d038644fc13f87671d860a1c33d8ec50f351d9e14387d48eaf078c3644755831e06343ef46d7856e43a2364c6c90ea9078e13f82870ead077600784d100c60be41858ea1217a006c00c85130a0e14842a081dd03c6158425686d703a215ee13e810d023615ec14287670d42153445488cd11bf0b2c85c47678c923b0457c457b850a238c88188c483c7018c00784d1217a3a8428985070a421504195857b03ba0c2c00d801505f2042c3b381e291ab04ec0fc47679dfa3a842a085210a0e144c85e84d1044a158c1fb81970ece07e40e18ec304fe19ec7628e0083c73a842a085070a2608942b183f7032e078c3b3c13b03ce09f20f1c1e302ba07e41398141015a09fc5108a071c0628520f1c27f1eca28820eec30b002a006c8b381dd050245420eec2f9095a158c1fb819703ba11140f1867b1d86070c0fc813b04f9078e351862b08b20b2c8bf893083bb25944bb895920ce252a007c063001e158425681dd063e10ec185801b03a200640f1449784fe220a0f1c1670261077600784ad05f2125c23f81dd14fa078c3b3828511aa450c4734767850a22920f1c28511bd0776031800f06160cac24b847f095a006c0e8831f05f21d9c0f191af03ba0a1413f888e95f309fc4444aef850a)) (q (ReplayFast.packedGroup 6 0x4740c3823b0522150c8818da3216a03ac12c80dd01ce065411681df0eaa33fc5ee8cdb190a348468680230376395a0efc85d1232243c3f985270323062c9164187830e0a1444388910a4e476c124922c830f217436c8919123644ec4878911068e0fec833922d0a9a0bf40ec8191030e077c35086a70d3e192433c858d0c7e0f3c3ad84eb072e12dc19e9040a36745c48c98119146646cc918c285110e224443a8527068e11148de51b39232243c1a391b3227d464e0379192a45f0a442a184d50aed48b62a68ddb9bb63e128edc5510d4218dc79a836d0692476a7add1f71eb5178e33585e3037d1ace3598660a3f3278450191f90af70b2c1a3857b19813e667cc8686a44b0a2c8d446c9831e1b2285ac23b216a098245dc8bb050a252246dc8db050a25ba8d4c52d069e100c7a9856c9b7736ec8d451ed865a460a8bbc537028e051407780f10ab501be0378dbb00de46a27e7c18d1f9d456e11885350cc9449630f866886a30d4411b86949f3b0ecc77d4f2d9c6e0a147634e379c6e21ca776cf2f15863cb272cc75b1c6615ba037cf9d22ee01bc72c8eec94b30b2452c4e599cb247f2776cf9d22ee01bc912912523da3bb2892d1fb07fa449448c82fb03ba11fc4774e599cb20ff413f82810e62449417d81dd22b546b672d82970849436e08690da80df01bc90251779f3a01bc8d6922f050248b413f9176a45f3e740379201235948ae1fa8e42a35b48948d6922f24560a148bb522f910643f4448522d88fa21b2915c285123148a613f9124a42f485c48d5227850a244272cc2811cb148968bd891e957b0ff41ff8abca44728d4910c27f12f1461e06083c107053d5e1fe8f568eb711142484415a18612cc4c0406f9f3a01ba06dc4151db101be1f78119243e144428c90a704fa004c3ad918721ce09ac037826501b605120c0c3ef023206041f3521f87de0464771921d86520fa290dc8731e5a218a90cc2c91cc5485e1428892a42b3ea42754fef86763fba909c2c90692453a908c4490a6612cc907c19f08d14836702833120fd462e7608fd5091d45d600d83649f730dbc87d8fc69f3b382c901918b1f7245d48fe827f058e0cd414091a310c204641f783551f3a41928bad175241d3dfe1fa81191efd45d68ba828507ea222490688829e0f3c1c18a520f921a244448583f5241b0d548328119066a0b1c7cec3e907f20be47ce4fb99f7247f419a82c723030bec8abd18106293ee67dc8eeda2ea0a14707840522ae220c443810d066a3bb2904c2fb06293ee628e890d12160fd419a82fb0ac63ee4257847f122d462e9048e0b9c16462c48a5209a41e480c904827f05920a048d18417241a218a907d209240e0b2490782851112105c9068886a41f244420b890f241b0d1c8a7520b84fe21928d6d1ad122148268f691fd236a23328f6d1ed240f11f448c51eda3da46d41428882a1730bec1658e63217218ec08686771e3609f2902d1af2345239e8ba88e6a40711f4398520184fe468a8ffd1731219382e1408e0aa3fb09fc89f51fb91060a1448551f99112062c40c51f78c8e19828fac2cb1cc647ce87d8460918b23141408a14a3e322bc14089f2a3df0cdc18a4f159e2a19328f6d1b512153b262938ec8a3d712c41fc9182a0a7087482951e9a3aa108a8f3c8a5050227a27fdc4b11ff5479610d821910293d567aa84eaa3c7086c10c8818a3c3086427351df85f23b028eec6791baa3d02777ceef1bd9476e501828111714766162833523af385473151d58cba1a423f2c21d0fc9474e25a9104a3a30a4457451cf8ca61a1a8e6c21b0432206a8e5c4b50a5e15a26fec2931bf947261628deca38f0fe476c51c387f241c22dac5b5016d45de8bb90fd227d470606b91028bd305bc2c185e903891d760e1875ca36b0d24162833505f60dac18a91b18c5e18ea711c5291c45469e29183fd234d388e7118e62a34f0cd46f9518985f643028c3c06f028d45fe1a48dd8a2f3004c73e4f7b86923dea20bc4171db1437608790dca2e345d48b348b5916a250a8b7c24104ed410e2979042a2d714944c0516790c24566140890ca2af0fd40608f69028d454617d833520913bb673283fb1dd944de1949136a2830a0442d513fa34e217a89dc5290a4e23e289cc8630502243a851d0a30cb144d689a896307f6255289ac3ff07fa251a1e6c2fb079944a63f982810fb5449643782811235448e29391249b470a442a1910304ee038c8c34ced99da36842108da2a2330904121801c9e97017c7a551138aa2444629485271325441e17d9048a20708ec1488543216a09a271ac0b91c6a059287ec2fb1f8110161fa8404a0930fec7768dcaa05f0bec6df4f41889212f47a08f629f3b0c5478384229b7f0cd46df4f5787fe280a762cec50d153c4e201900c9d9f3d5c70d4e4386a60ecc1c04e0183863e721e6c34f08063cf41e64df1880615a26ddc28504fe222a577c34f22512ba629e823b04ee1d6c87e440587821012561c0ad02ba050a519c23b052209e2469c23b052209da463c01d04824122385c2df205d1256155830a856f0d4c76741e3872a190c325400f83c60c2c15582b70572003c836907a88fb09fc8b7440581820e2215cc00f08fa0ae41f883bd22c90ae623e800f1c020c9c18582b705720aac23f8ecf1aea12541fa831f065642f417c870b080a) (ReplayFast.packedGroup 6 0x376a257c1830232064413c828b095e23269149216895f232425788cc9193481c257d09922f9060e0c190dd00de0fcc74084af02ce0f0c2868e89087d22fe11d81191bf922d62088f2888fb103477142fd84fe25120c1c18308fa463c037818308fa22bc45a919321720bf245ac18308fa22d245cc2c722ad22be2048ed888fb01bc1f983b71d0212bc28e8e8908f922b625a81c3222522a633190d69103484c444436998be34920c1c369030622d40c0919305fa42e48c742fd91520a044f6418180de046413e840b0301060e0c1810d02320bf447688b311d622045058281117d22061a48403079e192c31c8e630596479a17ec1830232220417e88ad217247f44ef48ad93e20a0445642fd830604341a788af08060bf41e7864b0c72486217ec2fd244a2ba217ec403069e0bf41e7864f0d763b84140887885fb0bf448648af9c6642e44f78281115522068f8920123f1060e03790a704fa439c0c18dd31ae921ee296852f13851f861e1843e8e6314b4201834f1ea615a2365c3230d950bf64ee89fb132227c46ec844505f91b2e075843e88fb059c21f43698d960da4142847d0e6242e424b473184fe22121b4c73110da0da43b388608e631cc43f08349069e2a5a3f0c93f05920dac140863b1042199c7d147318e620d241a7828113e11cc63b391588d9706448c9819123a21b2c14288c910f622bc45c889d088a08c429a86d5868e3e5a365c19123450da61a48a7c846b0d241a78a98832301bc1f9840d20e21b5484d418787ea0e0a087cfd51bb101be7058dbb00de11f4398806f821e383c03740978a4639fc3f0406f830e0644365806f088a025c11d8285046a220422285231cfe368c3f08349115e0da444e4191821e383c0c386cb00de025c11d822f03222194439886123720bec42f4191888a233c29181910ff61fdc1a486951e21233e484852903222022365c10f1c1e025c0878ed907f2105c03788cf04760a143658881888a22042918e488d9704641f7851907d20be429485510d9622dc1b488aa919f04641f780970a320fa417c810f1db20fe420b806f0476233c439885b0d96373a467c097021e105c037823b119e242429181910fe1233e04b806f02320fbc08784170a320fa417c8529032246dc40446cb8d421a7c33c8dd51d86380470f4505841201e211ac8cf116d043e365806f088a025c11d8505046a1b2c03780970476043c7098864821f1b2c03780970476419c0874235846a1b2c0378445012e08ec282d1af050a172a11ac1870d9601bc2228097047608bc08e916722fa08d489d810f05020d2448790bf0a091b2e36580969c6f123c7ea83d0872f100c03140979b760e5c23e8096872f025c0378397088a148c73f859384fe0a143ef43979c6e383c04b859300de111414285cb22fa28cc0868ec9072d172e1cb834f1b4609fc43a439784fe221a11cc34900c71a8434f86491baa018c1e740978e62025c707909683bf2434331913c812f164c0379191012e28cc0ef810d1d92218a04bc24d088a0f1c89a917d0a4644e4884834f023a46a472d810d0d6a1adc85386950c8605ac04b83970472172c7a741df8502077a8c8c59300de425c8338e12a2130a2c13c810d1d91384e1fa886310b60fec6e78ec90d52043432e8e130849419e89d8281121e419c17d913ea12f164c8b390b9227d0da62a886a10c6e0b2c1b483709ddb22bc43d88b9068e368a561d0971cb5164e2c980db2409164e7768ac3235e01bc08c827905160a14291827f0b26221a776d1ab158744248c891a30aca04641f7827905163bb443188611e5e2b0c90d4eed823209e414583ef050244e4776890ca35738dc7a291aea32338dc884cf452345410688489609e8b0d5490f4ec78a4e14a44de4e3780de061c4758ec71c6e376a763c2851d8e376a467c8cf069221cc6d188809c67280414088b69c1b018418d4891846214bc33246cb8a32487a2dac35d1e890b361fe8f7b1cbe385a0ecc4b5239638cc2484187830e38340c3828103b10b0e13f88fe83b30a1448a4187830e105c08e917100de07641618541059a09fc8e08236859b21944368349059a46ac42d42cd888a14a46e786a10d2a08bc13c8277021a070c82042c3852208d413f82379122222443a84450692368a11ac86510da1b34365885b069211142948dcf0d4218dc34a8e6306da08d411b82c3059a16d20ecd17100de061c8c8828103b13afe2588ebe83b30a1420b92270692150448c81d9235728cc469810d0386410487141d99232105c91383490a8223cc29484450a9a48b435081d90d2a436c820519185020a14037829111e614a448c922d03161fca087c281244d01be037810f0502464275fc3f91d7d46460379190821f043c4385193821e2582819c667206545b620d85749f1f063c2228f8ea2b70a048ff5121850a2432889d1210eb5376e6ed8552a083192433c83cf0eb60fe4258857c9caf023427182030441368e29491bc990b070c258849085fb456c32541879b76061c13f9171030e0bf46428da3146604342a986a10c9244e473291a29b4745b489d8c8505022194431906705f647f2642c27f023228cc140885b10c6373c1a386a10c6e0dac165913e85fb061c037810f2355061e8d991712326061c917923105f90cf6350911285fb246489d890f1222419c17d890a830f)))) (q (q (q (ReplayFast.packedGroup 6 0x39f40cb47d789623b5a2eec5dd08b11f46221919a8f7b252413f8a048f5f147428f87d70fa21ef43d786b30f51494e20d8ea0a1f3147c3554e378886149473f4ddf9c6e0bec6ef84ff21f138de17d8e36a4a312ac927c44d0941483e299920ea49b113426b84a09d4b147c75241d19ece074270fce1f1b593b967878ee4a497072c13e4e8780263a1a924c33709d5485690a8460a29b0b148a6524786620ca475a4dc79e9e371a10fd235037a087a922c3530a92035c1d5500b8a3e402a921c323230540361fe900ca483149c1fd8df2a47f0efc1c44e358122053471a523d87d60fcc08d4eeb86a63baa91dc52315f11ace1a484450596116417d86b29f4b3d747e44dff9f120fc41d88cb980860e0265bcded068e37fa63ec34f1f0531e625a849087c30f8413e43df8956073c13d82770a2e029c1ef84a4985311347d24b3f967e32dc6144c7787ea0e1a639c4cb1d692dd62af8142967f04ac614414f829e022c2d7457989be0cc42bc4b3d967e2dd40958b3c967f049408f8b3e986f31cc092811f186d31ce615812b197130d661a8c1a98df3084639812118f931b6636812118ed30d663c812118dd30a661a811f185132de0928cb68fdb214c403818f0fd921fe0c4818b12ed216e42d88ff031221fa42dc18d0316216a91ac0252469096e0d981af04b6389291cc1790c253a9e1f88ea68be30f1c08d421f8be2087a91bc54b091148d60de8054814b029406c522d802248b2919c3bf087d48c602e805b184d48b600c82d29caf078472b47c389563c823c0c7810e9e067c3e1417b82f606b2006c009001a0662914c4b9212a489e10e868ca2cb102c8b283e2a44b0fec212521f87f20f8a90ec515243a0f927b8cf710ad9486e1f78e80a42f12d44548f84a4170cdc163920789ca3ea422c410b8216133c24f52058ce61ae28fcd02b0a9947c684a8e551e6d436686c848ea1e7011487951b18ce246c46f646258cc618dc230824906dd052e2f586248223024c0a581109cdf056473751e7899a1282825c3ed2095476e1e083aca3a318dc30c4d739a8a093c6b951c1889a3b5a8dfc23b04c944c608c91309d97144c28881191d963b8a8dec2f9093d3b6e1fa8edaa373408403751b7868e0e528dac1851e6d3b1676284e6a36734fc1c88d46a3572f7c2328beca3273ccc235519184761c3a2c7c58f1c35433622186b50d6e1ae4331865f0b1a43328c7ced7039e3d9276bc4ab1dad3e962548fa4916f0fbc45b518787ea461a7efc07f1fbd3ade03e8eb6822f0fbc08b516b8a7a09ac8ab45878092161a8b3c14d21ad458e473806ea2b7198c2304f559eaa153a2e5c5cb13393df61dc8f7ca2b312c427251578786156a8a0c2c5201d37a61df8de886bf057c21240d587fa385a05dd119003a02ec08a835f01a944f62e28596a2730d241b74f978f9a3e5c572510981c60e9a6cfc27f12852fe65fc82eb1b3d3e9626584a09a23159c6884e8b9aaa3e946814e01837a008208bc1171c01316613f914095a7346462c81e11ac500b60168e8a83032afc0c08ad2a207191c77450f38556007285ccab321722c2a86bc091019942e658a8a93236a2bd285ac48d038d426e8df893283bf146428b81dea1332fcc6b181bb1a89035606a80aa8f370fbc3cd5097865e13e254ecd731b2e159c6cc479b86c6045c90e83ef07ca045c00e4235846a1e6c54e4ff58a8e3d3c28d4fe1891a3f82548ca9117b23fd467d4f4f847a425a548cf4f1521425e11f801ca0cf43cc4b74fa3866a10a27cbc3ff157d3e3e4ce84bd13353d6e8b189189ea70cd44f04f4f837a06dc5ef4e339c6628a2788c0f502813c1613f89329ddb3c141e24e33943a38ca548cd351fea2f9a50eca1d07fa28a204fc3351521027604e809f0a3521ee291887a9c93051407881469c6727b450e91d913fd387e2ac8d7a9c270ff48ec4e0186c60f926fec54f1c3645aa411c27f1045376e19a892e9ba70cd41628dac98bf0a341664ae9923a262410e88069533278413f8924943f287c13f8962952f361c6be82eb17e523ae25588e787e6158a467c4b51bed23364668f22917f39542b44881a416222204bc8bf012e01bc0b38880917f025c1df806e916f04641f448b383c20082440c06f07e6030443cc3890d973da40a444af9eb6376223ec40b20c908de21c8323087d077e15d911883230aa41734183888a123a0c0c2fb14c5025e9019171088a025c11d822f030606040c8827f088a064489f82cb0502219442d83490a523e520c8c191050a08da0c8c91111e6242c1a485291f2d0606037851908fa22fa04bd2030322025c0c081df095e482c85c827f10bd12be14081df8322025c0c08881030606448be85230aa20a140ef86a0812f11140c8818323fe0a0445b809710c10646257818310f2064490145cb84fe240a0c8c6cb032201bc22288b311ce42e4140913f119e172a473c44500de0a0443288cf1dd922ce3658191116608dc42e48b38d96064445990b9050a44fa459c9111f1e265243cc8b30d96060c8ad88788d9701bc1f991030a860a4477e90b502ce1b2a43cc445113221e46e786a10cc63f0a467c4110a823a82466cf3f0eb512be25788cf11ce23ac4664a7d8a522be2475c27f0502484c43248cf830612bc467920711d6222485c91fa91d70a149098910919f24344fd8885031e) (ReplayFast.packedGroup 6 0x16dc58d82d502ba074c59081f9005610ec1948b31061e09cc0348b1d02421aba04ac14d0116147c0f380c5026e2c9408e8b1d00ba025472085870b7608242e98b3902ca0cc42108b3680670b5407a81c70bae12b4019817b1ce207e2019c1c70bae0b5407f85b709ee05742af85070a1a142c25681d304c60a2c02b8013006600e40d784790a0a095c0fc814904e610ec1fc8329248e0fa41488b23167a1ebc35887530ef22c443e94b2385d22d6221dc55f0a3a147c285843b1dd9175e01b8e7a8b6f0b5405580e90bc90b565d780ab166a03cc5b080f30a3a071c136825504b2074c5b985b717661a140f381ed0b722e945c885e702df05bc83a41c78156074c0e38b23172a03cc0738b5116ce3ae47388b40838f02ac0e382d50bae17960758b288baf02ac59a42d5838e03a40738bae84af2d1c5b78eb916b5071e0e380ab03a60b542eb8b1b162e3ae412b8b188baf071c16a80f301fe074c2dbcb4b16e63ae45b0450596922d7c75c8b7085ab02ac283850d03a6099493c8b4316d63ae45aa829f806a015a0e3c1c70156141c286826504d339c493c41c783ce13c414f84f7015639c40e3825781ee2cd20e3cb1b164a2ccc58c814d00ba022c065c0910b0d02ae050851d019616dc0f385d704da09340e3825504ae02ac04184f104d23a7414fc205041a2e9a134c083008e2e4c5b38269173a01740a68de50a0909a628f8b670d0a39045a88b77026e0312055c5d70a3a09b40e382550bca09342db81e701962dfc5be82051d3a021c05541c78bca175c28e8b4501d6071c5b280f7169e02445c18157169a09b412684f720ee2de20e3c5d7168a03ac2db8211038e2da417782ed16da43e45b741c78106032c5a6816f0bae2d1407b85b703a605341348b57040e017402384f709e22d7c5b185a70bce071c177848d16b20b545ae4269829a020c0658b4d02de017428685070a3a175c1368b4501d609a412685b7004a011c05080910d0a16e42c0829f090e13dc0d58479003a00fc5da8b7917612d3628685070a3a175c1368b4501d609a42db81e7090e13dc23c8ba305da2e825a2c5b703ce2e942db851d0bae179406581e704da2d345a98bb3019605bc2db804f0a3a175c2f281030a3e0284062813704da09340e98b7316f62d147204b53849a037412c8b4f16a62d5c5a88083040e3a725a6c5e50a3a175c136824d0b6e079c065804f015a040c12c8b87174a2e6c04182051d3917962eb85b703ce028428680fd0bca059c5a6827c96f3017461c4b7588263a825a6c55f0a16459408d4b458b72179c83a45e58b6e05a40f3850d026609f22ebc5b709ee2eb417782ed175243e45d545b78196147428f84f709e2121c23185d716922f2c2db8b9908f22f0417582cf177516de03d85b68baf147424384f10196074c04382ef05da175c2f2851d090e147c7358b4508f20b3c5db4b458a3a2e545cd826d01ee03ac07e824d16a22d9c75c8b7c8bcb0bb4177851f03a6165c2ce867d061e0b3c5dc8327176d175e2318b4d168e11e45a085b7837239ac2eb8fe8818b00ec06242d5807e147c16a40cb8a3a13dc06584f1090e16dc0f68b8b171e43e45c645b78a3e16dc1678b8a8b6f074c0f290df17762e7c5df82ed04122edc5a28479064e166c5cb8bb90bca05c485a43af8086031216ac2ab05ad032e27b80cb03da0bbc5c740cb89ee032c1778b488197147427082ef05d6121c2788b8f17962f0423181e5174608241938bc505460c447f040ab89ee2e12050c0ab014203dc5e340ab81960b540558ba885ab0064008901c81570bbc27b8bac81432f1c0659057002e02ac06980e501d602840d68b8116ea2de45c48b55172a047c0dc82490e8d02ae82b80cb178e0ebc00c801101562e3c28f82d505de2e2a055c50d0a1602ac04780cb178e0ebc83b80190022147c5e482d50a3a13c4243912b0b6e16547358eac8b6f147424384630b6e3ab65da847905de2e5a5dac2ed204916de71f85b703723ab47f48e4f176a09cc5d3512b85de2db25e4c0cb178e0ebc83b801900222dc48958595008e147428f82d5177613c42438bcb05d62f04193832d08f22f145e48b9902b2083475e512b81960064008851d0a3e39ac5cc82d5090e11e45dd82eb178141de0438083170a03f45d643af8a0e147428f850b06420c8c1a083af07892f1e06580190022147c16a84f7177a0bbc5e345bf8a3a41da065c01100ae032c27b8b328197032c008927901a60064283850d0a3a147c16a8487165a0ba45978b3508f244aa065c01124f2034c58d824d20ae2c8404780190a3a147c58f82d5090e13c40a680cb165a118c59c85bf05d216245978479164608340b681a8a4f314741368b28a4ef3dac73981f8a1f300fc87c4b45968a2edc193867d061e2ee293ac185206949ce3f98755103949c67958e6284bf09ac12f526f87860eec20e4c6f867210a2619cc3318dd30e61038586986b30e461a526d9936093c67d4e779c9a39dc0aa526b895a3a02934c52715f1499e0e7926580da07e2931c2750a3549861658fc6a4bb49744a1525f859224a2066c09102b2033292ec2cb12612da65b884f716d1496e28e8488a4b31f4c0c68752a4af243c92ac2830ed1219e3fe89650316219a86fc51f059d2e361768b8c9b63437c6d888d09f6f0c747db84608e8b04ac3a24e7d808a)) (q (ReplayFast.packedGroup 6 0x1ca054ce25035d023e12c85be80eb080c2d4407384ae306a004c0ab0ea500162778c15184215642444003800a308c0048003038e301c03a808f00e6302c0a68329183a017c7224073800a308c1918c1f02d616dc60d4003800a308c004816b1836071c60380051846000c0a68c0b05aa2f3419186ae800702a40e38c0700e6303c0688c15049a055460b816b183630840028c230006302402480750b5e169c30385e705be06640cd8153182615cc6128273052630442b281c5098e06960e9869282a706ec0a9419980e6303c0018c0900ea141458e4155838e301c0398c0f049e03460e38c0700ea023c2c380a9800a308c02f8329183901ce0018c09015200640088017167606b40d7846f1fe900262608323183d001600b8005181e0a8c0028c0f0012071c603815902d6306c1c88003181201d404780731c62017458e4073802e0342004c005181e005c039800901a3034423181ae8013305c0aa816b1836023c0e38c0700e639bc2e08617000a303c0ac8391000630240538075002e38c400482e108c606940da8c2504c63c0c2a185670e5905560b58c1b011e071c60380731cde170430b85bb000a303c0ac8391009201d40aa8e31040e176a0aac003181202a459d825b08c60342039c00505fe303a002c16b183605546128465038e301c1c88003181201d40cc805d00e630440028273182d06661058c13033213047368c1e82ab071c603815902d6306c1c88075011e05540d28e448417071c603815902d6306c1c88075011e1ebc1058bcd05aa302c722805d04523042006c46504d20032114c003181205ac60d81c7180e023c1398c17049e0a3c737420b8f5e071c603815902d6306c1c88075037600342328c250332069602f832b183906660e38c0700ea05640b58c1b0722023c722400d8c2a0034170415381fe2f32001c003184a05ac60d832513a5000e0b58c1b0452303c23281c7180e023c00184c1183e0c8c18f8c231cee3072001c16b183608a460781c7180e054c02d804900ea16b42c48199182609a410581a500062f320ccc1c7180e08a46078199049e305c0b58c1b02a601d402d80490b5a1a0c2cc84650526159426384e1045516660b58c1b0452303c23281c7180e054c02d8075011e09342c380d182d6306c0e38c07011e130460f8323063e308c0688c1c845308a426087af183e11ee7368c1284530bfc0ccc1c7180e016c0a9808f00ea161a0b5c1c7180e05ac0ac832d184505ae0e38c070b8e189c607824f182e07b45e685cd08c6093402480750032004459d816b18260c8460f82930982159429f9119033206e4606846d08e6146c61280a91812016c2d686830992122c2cc4199838e301c2e3824f182e01d42e68463049a05ac6098321183e130414980490a0a30441398c0900b606642d6816d0d0608a4606416b865e01d43d785cd08c607b45e681bb0a0a30440e38c070b8e093c60b8c25164605ac02d847a964730942718b218642307a313c4790b9b071c6038075011e0cb419383211846307460f815900be1304722801907160b9a2e3c32d1846071c60381590642307c260808f00ea0c9c60e805f0b0d0bfe00b82a284ab0cb41938c2307963072105c7af08ca3fb47258c0c82ab13041928c1e80ef028c13c407580ea005c0d6807500ee3094107825480ef01d400b8e7880eb303c1068c25065630741978c1b054a0cc46118b21183e081460881ff1826082c60b807700ea023c00c8011223209cc60483cb02aa171c2e68627060a0bfc2458c190b3230340b68583004a38ac5e64b21841a05f61928c2481572c8459d817d02fe02ac6104b2180360b9a2d2ce730b492c761398c10962f082485a4b118742301a260c087011613024e9c257183d1ebe044808509831304605425584aa305a3a9c479035d176e0048c1105c2118c7b545a5a46a3032151c24d035906a60cc80038b4a000c813400785460c02002c1570092093c00285a91c62176400581a8800b001400385da8d5f0bb460f45bf87160e442df469389c208b2342c2ef1831081e02e82070b51184e34e8f4684b3305412c8c068b7f036460345b785da130616a8bcc84ab095460a422984de15940f285990452122c26d84e109823092282c05d204511ee1398c08887705440d3c323184500060d386931c7e000481342d581f23052134c1b7037630347258bcc84af0bb45e681ed984203fc60a416b83fe012c0cc85ad044205ac0b8868303a630442618273091609bc85341c7982a06ae0758c2082df1354750832309f104de09b8bff05da36b209bc2e905d63012062cb3f18d502ae1cf83990a35028623d81b2812b373c4e94069888611aa019c0ab006601a458f809501fa2cd204ac0ab165201a6019806901f203fc5c3406980662e0407d8bae806702ac019824d24f20a7c28e8033049a09b45aa81d300d22d0c0559279012a2dac07485be812b3adc2cf85bb025600a428e851f029a459c757838b083e41e2034c033049a02ac134403382ba02ac0e981c70b6e00cc93c8b1b00d2040458c82551d721a145958b170b72079c0f685e7164a05bc5904069815600cc2db8b1b09ee2ccc0e380a1095a01a423c809524ed01a6283850d0b6e02ac019927905aa03dc1318b1b09ee2ccc0e380a1095a025493b81ab0c2602ac0199279095a2c5c27b8b330116) (ReplayFast.packedGroup 6 0x224031894f06920aba274c56b1bea13a2262c58d098a13aa276c4ed12591526829880289db16242a4893f077e13b22a4c5890a9213b22c4c91907e614122b9c443241d15261e183b9130a45044a74545866e24b2207c40f0a92151485e89848a8b1514207854909a225ec49683c307720efc4c2894f127e42748e44549925a261c2a489850ae60efc49f914d12e515ce2a489850a8b151420784ed89da10e22a4c40f1e5241ea2a2c40f07e20fac49f892d12ba0b14731863d0d5238844bd84d10a89132e16590b721f61162262c21d1005103e49684cb127e0b142078985098a25742068409130e163c4a744c5925a132c49f82c5081e2614731863d0d5213142a2ce1b130d1316265893f125a0b14731863d0d52103c26289848997132c75344ed82ce41ea207c40f12e6253c276892c8a0b0a0c3b944ed88fe25ec16f84430a623f0c330865308d6200c0cf916b12050abe157893e899712b490144c5882240a44a740d181a236da260c86d051201bc3b9447b8a8a0eaa21dca0101661e721e8c189031625d21cfc4b511523f1a1cccf9909c90e5e25c808e8633010c74742af8a3e15241a983b11f8a37fc1c08f67055d0bfe1f9843e85ab02a4132410f85f6043c24742a3888605ca147c185233d09a61a98efb0702010c16982a901ba0eaa131c65f241d0816145820484b70d1412cc2db0755095e22084fb18ea128212ac26b1ed908a60ca8197095a39a2111c2c9058e2952110c14d02c908362768562841711d40d942078a7e104c26e8574840b08ec77b41ed83da07f441641d780c2075c74541fd858a20d20f6c2c91069079672a8fc683a312d43ad41c5808e06ec0ff8e2e83570b2c7dc406d807601b2094c129038a06ac1da8ada835707140d583b3050e25520e2c129038a0f0454941c9856a0b9a0e2c1c502520fb41f881c707820cd48838af4838f0f0458541c582520f0458a412982520fb45788a8d07e22c141da8ad5066a4902094c1ab0252071417d81c6825306ac09481c5850e24ca094c1c50252071e1f6828712c507161f8828712dd04a619a81c5063204a427e854d0d5204bc81c4129825e04a421486551bb1071631686290c5e1a8c323865b0a9a10a409184fd1bb106ae3ec83f10f560fb43df82fb0f920cd482483b50f6d06a67cb8b0a834f0cd47838fa2834b3d7423041a38956073c0fc419b867213920ccc6630bea3f2c22d4193899a15da0bec4cb238105ce165845882e305f40c981710a4e14a4290869b02e615da0b8c1710327148c4b18523108e13ec2a986a10cc61b14576417189ba05c20bed12d12ad05ce14889bc82e3149c2928529138e2b7c55c816b88223bf20aac3fb15b1054e5718abd15e5044e288851904c5034609b82ef180502ae17d8f3d07a1023e221920681130d3c1cb40758956073c2524073811201d2006c4df00170cac252400584da1564081400382e6184a000c0011836000c19680d11845000e0068c1f03da2f343428001183602ac0028c0f03fe07b45e687af008e0aa400185a900be0c9c60e40038bb2000460d8327183a017c00582e708c6000a005c1ed179a011c05587af000a303c0ff800118360c9c60e805f0b4e17140dd80731822023c60b81530aca0a4c12682730346302400582550225054e0558005181e07fc3d781ed179a011c0008c1b064e307402f85af0c0e06ec0068c1f065e3094271822103a601cc6088b3b098a30842458399073e0742047c0ab000a303c0ff87af03da2f34023800118360c9c60e81bb1d7a17b40068c1f065e30942718223182a023c60540738002306c0558005181e07fc0f68bcd0f5e011c0b881fd0bd60c9c1978c1d03923092006c0010642306a001c0ab000a303c0ff81ed179a06ec3d780470351000612b8c1f0002308421d8c0b01ca301c0ac81a6800300146078257183e054c05581ff03da2f340dd87af000601cc006838b01b20934000415388ca05f2006c257183e02ac0028c0f03fe1ebc006817c80e7095c60f807302f9023e07e8c2080e702ac0028c0f180e095c60f81ff0f5e00341c881a680130f5408d400580e6307c18f8c1d0012306c0398c1f034e01cc60f80ab000a3084612815304060a9402f87af03da2f3402380030b5218440aa8e4d011e0b820aac2030f5e07b45e680471d7a165423185a481a3064c60a4073801201ca055cc1301a202ac607800988f20022055c155182205c410281ed179a305423d8c1f0982304c06880ab008e0cb4193832f18463074612816b032706ac0ac8c0682d7123402e85af0b5a181c2f584c3034a2c5a0aac1ed179a05ac0dc8c0d08f6307c0aa8c1282d711ec60f84c1182603440558c15033205ac1968327065e30346118c1d184a017c7f4820d0b12064a0cccc1508f6307c2608c1301a202ac608805d040a393c2c4832d1846064e0d58fdd180d05ae23d8c1f182607b45e6815583261a12068cc1b03da2f3473686ae815702ac6078e67184a119460d8b211cce30940558c0f08ca306c1938c1d00be08340f68bcd008e13040688225065a07946118c0d037200946108e2f02a705440ac8c0b01ca301a068c4c11cce30940558c0f08ca306c2318327183a017c10681ed179a30440b882ef18320aa4173832d044a308c0e98b170bd630847ee8b108157118c0558c1f09ee1212055c4630012))) (q (q (ReplayFast.packedGroup 6 0x6941a781c707f60e543218659187e108c19a87a8834b230c14487b48247048c45d857d0c020694567457d8a52148c4e241a58c020694460818f12a1048e293834f0246153434f863f072a100c46d4123869e149c1fd8601072a190432186490cb23994912906f02461e9a0b8c129077e0ed41e0861502e114d622285dc838f21ec29a89da830309fc0314171864e0cb42ec832105b6071c0b8857d0302181c532833505f622e456846078a460ff430389df0c2f1ac414b8e5c8c0f0ff4817457d85b6060456a91a714bd0606293834f07f63b9a0b8c181069e0fec0b88a8b162a41bc29690a28303060456d8a631f2e36fa0b8c3fb02e245445494171869e14b40b8839513da191435d8ee1047626ca0e3c327065a176416d857d16062b240d481c714f214b40b8457d85b615f45828ac50806148c1a78ee68afb1ef416d8527069e15f453d84031dcd15f629382db02e2078e201906682e30d3c0f18c7c825318541da8327065a176417383c1077e0b6c0948ab515ca05c42be85b715c6189c30b91f88afb17645708add0c4e49a2094c3b5064e0cb42ec83bf0782184c2be82e70252181c1da85d90c5901c67b4906d00e118b611d8e1b0d3e1aa46ea865d20de296c4d490e913c1181e2ec8abf0a5a29bc19a8fff04762722300c33b23f104a65608af515ce149c094860315e504a628c85b715e204a41c382bd24d22bb22bec3b50c260c9c19685d905ce0cbc1e083bf0a260b6c303857d0caa196c32a85190c5a1804538833515cd180633886270c0119c61ff833514b518b633886851c361a9c30e862d05e11a1609483870a9a0af481546718a4e148c560465b8a2e146424f85b70ac2054c1c3823b057a185c76391f88cab3e5c57a461786760cdc53346078c260cbc19385170c0e09bc2534607876a0c9c19685d907820efc28c86150c2e0e1c09486070c5b189c88783ff058e296a313cadd058e299a30bc2bd0c0f39d4300860715822afc91d8ab68c2b0ed419682e7065e3f42309c0bd01860072303c3ff15da49a457a460195ba06a455a926915c117d60698dc682530fd409445ed8a5a4692085c4a90215152600b8548800f0c3400345eb83ce089a2f3c3b52489044608f81108bb712a48f345d987da3b7a2e6c54124a516de2548c728b4b016491842b185621b5a2a4c0110f3508f611e90ba8573122c15c4175832a065c0ba8f8a813700fc15582d28013026c09c80088a8b1444828413782b6159c7c340d1826e03446d244c5a0123612207c3f1077a10da1e7c2cb1dc9053e83786570cb2198c35191011f85018e0a7898500c625a41e785530d5219747d1892c879f0f3c49f8973029e13b44c243cf9232018c4b4815f0ee6103c4c1851f07ea0f3a260c29b1bdd103e0a78985123215142a441a7a166154a0a7c06312d241ec0a7897b034e14dc260893f125a0fd44b9826908860b1c4a78fc3040b44946e441a7829e25ec0d3898300c625a419d8987081e14ac25c8df709ca08141ff894e8983069c4c18063098a25a20d3d07b00c613044b484ad243624b4752895d127e47641fc83fd217a261a0a7c14f08fe260a0a7c539123241ec0318969125a0ce40a7893f07ea25cc1638269129e16944ae8f7f0b6e0be4275829b034d16960318919125a0b1c4b4833905020a0c1fd84230cae196432d86630c42186c2c68461063a0bdc70084ea84d30ecc1348e26829f018c4b4814f098b24b419c82c5098a25748ec8e6307f218ec8c1858d22b11316031907b125a0b144b48417129e46c44b982f923863fba0a7d07b00c625a44c384c5127e0cec2e6895d07de0464496921d058a3bbc4a78ed906b60fe40a78d750b491736031896907fa476449644c580c625a419d89870b9a018c4b48919098a108a2e6d07b00c625a41fc83fd20ca2572262c4c50cb508164c389190d0e37547b1820521d9171e1ff8ffe8b8b12b475245c18c0209422dfc53505be110c0cf846a881f2464135840e8b6f0b1c031896906721a2434886211f7a1974338893f08460be41aa921e8b4b14bc481450588323a82276cfbd21c5103e207898700c625a41fc83ff07fa253c4ae8ed920f5103e4018903130e018c4b4833b0b310f3e03190210981053e1e7898300c6053c1c5841d12d2261c19d8603130a246420786bb0cba42fc1af893f0ee60d548c3440f9232260c4c3806312d2396c876826b10060c8c10e822b1ac10f3e031814f071625a420786690d5242844c2847f12e625ec2218504829f0f3c4a78987029e13b44c285a504aa46122d2c987079e053c4bd8973088615b435a86630a0b3f0c49644ed92f6018c4b48e210d52103e32e906f1259053e270806312d21bac376846308fe261470d86a90cba1ac481f820f161e10947ec814e879f25cc4a783cf127e383c83d43cf80c625a47f7898280c741ec1f980631006103c4c18919043a13b4208894f081a25741a7816707f225cc4968337058e13ac34486210c920c741e780612235018e401840f130613b41fc898700c60ccc282890312321666770821d1e2e1ae2031c063130a16560b383f30fc1163e29584b9219a434a2c4c3f1077a45ac04cc0a501320e0a282c06322d62612157c3bf1db5018e27680630826261a031c4ed07f21ac41458e1b0aca24648768505047613b41fc83f304f209dc08c811512ba) (ReplayFast.packedGroup 6 0x49041fc815d142a0524433809b0bb12dbe294854d0d42198c2228af91a160af483683451b46242a5b6c90f050a221a5b5c2cb12f52da616a82bd1f8e2d5a5b3c27f24a91db6141876c8f2345743c8493984fe24e2223cc59088e23ca5b2d0af11e52d8e13f87f096bf09fc3a348c1842e23025aec219110d2d6e141874696b3067c48b4b5784fe42225a9cd0b12151d563aa9273031621725a7cb4f16a3243c48590b712192d3e0c68249102a3cd440b4b4d850609fc3b04b498676227a5a3c9dd05f627ca5a2cd0b02512d068588914967f2c5413f8b228eb30a0c1408758967b243c59dc2870f190ace17382b307012cc603787568823150420841c78a4e071a3d4c3ef1e11152600c854884bb016c3d440a384ba028a595c0471c5d071604281c483af08440eb4b258956499a10fc085043d0ac629d82b09647342c7d2892090eb025c7054447850a21d215fc2bf088e116227ecfa509fa1d9a3c5c88505121e2a590c4ad1d4d2b466d68d6909c636d216bc04305ad164e2c9912891df2b4480b88ee963b0b0c4cc4b17929609fc5034b15a21a24ea212c3ef1ffa3c240ae806b084a0fe446d4b118a5209fc49d8e231be6471c4ac4b0f944209fc4b24b05940e3cd44fb4741896a17b239fc7411da21cfa581d0f5050e4522580cab9231a1e4a57ac29715852bce14687f095e301040a04aeda2de07d21f3c00f07cd2b9e294919895cb0d247c14ae3850e1d22411c82310092b7e037816895bb206c13f87fc95b30ca40074ad587f62c0241fceef107d1b2e1f8851f0182059c1df87b720421b2a568c27f11dd2b3e40f827f10012b1628a83e295833f3c3fd461381fa0394132449d841e080c6b34451901209fc413444f88a214542278613070507d60fa849d03ed19ce65c8382882310443394abf85162b0a55cc283050e2452375c6eb1b212ad60568c76951b0b2c57c43b18d3e375408c8ee107f23b8c28c90e685ab0ec416a4a8b869e261a436c5c50a3e0fd44364a7ba06a018a2bcc5790aed1d6e330866d0eb51f461a787d094e337341c14a6f8ac207ea339c6730ae90f6e2a183da862729bc189830f061a3142189cd7906263152537cc571b1a0c446bd4a678522483243cc0c107ea059c1df88788f8f04643e34a5f8ce6460a523cf4f04c9178e0c59059042e178a4e9c2fb1b55260e2668ed7039e143c4c149c9861a37ca4c1c9830ae9271e1f990471e3e025a4e2c119146526f67558ed6935313fc0b94987831a40024c2c2f90b6d260e1948e9a92f70bec7da46b385960bec35991eb1f6925ce00b917492d346ec87144d7889a135c2534963839e3d9403a495da26222da4a8c519116d253e1f584cd09523b7448c493f9d56146a496c4d7238124662068574920746ec344410982d20422478d1d50335236e8308ee303961d4a46cc4d71fa1230e5f0846517f522ee6c38d4508ca366245cc0291d2522a60cf904290db3c7c037486787da3c2a423cd73195d20d668a8cfb08ca3472416c3f1086d200e0de8be28fc312ac7798ef48fb30d546e847c78832412a3dfc2f91b951ef668285591a191ede1fa83888cfb03ec7158388891f123c27241938522064a092c30f0cf904866d88866823f047c092812118f5047e000811f1879196e89a865b12ad01fe03f8c57011a313203fc07f010235823dac4ab1d691ebe2b38da08f5733bc6d741d583aa31023d4c05900be30ba3cdc8f1042e291a2bec5270af91dce30983848edf146c3a9c36306c20072375cd9909c6358a36bc049009a329a357c3af075119ce192843688bb110c31d86670c3a19cc22e82f3037211aa2edc26b0a7a3e9a1edc29111a632142bb428f8eae073c1ed85db089a1b5c3ba8e9b099a44dc14745db87b61d5c0e78ed70bb6135c35743db8eae0f6c35846af8dae1dd21edc3db0eae073c28b83e1852609da1edc757039e12ac1ed86b1089a1b5c3ba84cf0ea6128a1edc757039e08ec13b828b21c20f6c76b83e109621aba1edc757039e12ac22686d70eea0f6c26784a2893b00f40cb43db889a1d5c0e7823b1dea12ac24e828f1d020f6c7c9428f8ee2449c36b87750eae073c25584a31dae1dbc28b850f04ee1bac3b088d3051e1d4e0e784ab0612499c00881308dd709341948ea105251b5e3b88757039e12ac36b85171dea1dbc37591270ea612c4251919f030a0c24933801102351d4e89387570a4a3b14376d19f042249d2375c7630eae073c3b886d70a2e09dc14584410e8e087437584e70d161a1c32f8dd5241e3d8c3b088d321c11bae3ab81cf095612c425c84a3226e438236bc7570d6301d41958ed68d5f375c89343e18a3a01d40e78d750a7a08ec1f08dd11de904a68a3827f02511a4e16391ee8c8b044489e86448d2312ac22a81cd09411a160e78e828ce3110c0c6845c8cb725bc2018948891f0c3424746458046020c02a46439bda4744178462d88863f0a313c52b07fa15b2134c53b04d1185619c84ea8bdf3f7c2f78e508c0f34646b181b71a891806224920e875f038c21c4395808a1aaa1c3cdeb075d0b561a98f24834b37547b141718a2e0b52094c2870f11048e4b2876f02be2452051c0a301b101c612083b5064e0b9c19783c1077e145c28c82db0c2604a430a8171093e16dc25584a70ac201c413a83871c9208ec15e8123034a236414487c6834b)) (q (ReplayFast.packedGroup 6 0x6344374411859610425bbcbd905d634525b9c2c912412a7e165846082ff05fc2504a4d949a2a7a5b8c309001d064e2a1819296df3e7c8f78b69896246f22bcc2910af12d9e70d86a10d3e41ec8ee8b02876b0d4c1da877288772d9c59e41718876247a082c51502e1035e06b810496cb0bb45f94b4fa232492a3d6c7ad12811df647b82870ef92d3668c8bf3037a358a3d3c3350f4d2cfe592803f0345041e06c8106964703ac81e4b1d89de034226bc8d90652135a588c14104e615da584c3b51e011d6e3ad8f848ae315c45ba4b0582f23aa255ec4b305f64362554c4a91edd2a86299819f23264162478c8f118dd225655082cb14f11e8619d83370f41000661b8c6d000112be16584ae8ebf2c9401d81a2815f02bc44a80af0ebd2a0e5fc8d9c8ea71d4c1f247a597a62af4673435d86ba1e9215dc5110a1e0aea2e0c52f0ad6170435b475f85061d7a532cab1096a2aca3c5c78b15520b141648a828f170b1c1648a568eb31d643c540af851202ba4d3ca65134e0a344ef4abd85d633a232ac54109b645b20d5c349035506a620e8d971f2e06a432a83fb15b52a7e54f82c514e5293616382c9149921360dc8d52905f213419a833b105d2136426882b866e20aa546c2c91ddd29f61fa82ce89d312d4274445388a62f7a512cd511a9e0ba46a944539a7e0bb46a1400d93a6114c00649d39d561282401c80320062f740dd8d0c900734e44018cfe93530b3c0684905859e131241fc84b106e20fc42b47119abe35741758be6898b13143888ff317e122e66ca8d8d091a355a0aac3911b15054e0aa81528f8f0cb43dbc32f23051e3e329863482a72b1c584840302a5055655e815502a51c4680282e917d51b7e8f484ea8c870b24312d1f3213d185e8aa90068bd30cdc2c545d9a1aa2f5a2c5c2c505be190a1c6d1a10a9d0a9e02682a7071a162a2e5c1bd16550ec64f182cb13e900c601885cb00620ec458e855309fa1a844d286631a150ec601883b10bb20efc70780c110ea1edc62c8b1d057a444457c45d9969a2d921d8c03107622d341d880310bb22c7413f88f712d223d22ecc3b10062383c62c85c504fe176447c88fd11ea24143e38339248223ea2ecc57d04fe23e447e890907fe185a1d8c031131e266447990af12d2264470791111c0500c61d880312405153673881fa898313fc1b743b1876200c483d442587de046490e43b1876200c40c04411935218921d8c03113d20ec45128529145e21d41e789fa876300c41d88a3f0e261c4408e85290a9a1a9c354858d0cba27a41dccc6f067241ac0cd815109d6080c71c43b1806227a429480310762383c4fd83cf145d0ec60188a0b006227a429480310a9a1a8431b85c5239227ea1a8ce7117bd0586143878e806300c43ab8161006210941dc852902ce0fcc7be843907f20d442a7869f1baa3b848be43518a5247ec7018e0a8583112425e920e806314a4160854f0d42058421284c10bb210940b082c10a52153c35084c106a2074c1dc83f3082200c413f85290a9e1a7c6ea83b11266474c49743b18a52153c34f8dd50d42198c93083b123a625d2018c27f00622482260c6631c1e2da21a8c2c102c210941a884c10bb3421409485290a9e1a84331926116ad1306294854f0d3e375435086630772059c1f9841108720fe47708b3f07623f2454243b18a52153c350866324c248821a8c4ad1d4e0582160c351058204a45a090850a522a321a8c2c10a520d444f28fa513b90d460b083f302ce0b0421283b90a520b3c70189f7058a10e4204832913a62852160c161084a0b5415e8e0f14fa2d02018c27f0a52153c35086790dbe2c542228af91bba00c416083b106a224da1d8c417076225120b0cb31117217646e786a90cba1a8431b8621084a14a40e9854b050609fc3b68129169e1dd413683351f4613040b085e9076a42141628371063a0dac0148065069a3a422f4cd9109ee358a1a8c2fb06a217a245cc5d904fe10947078b05162214a41e788b9161d2c465918928960b383c6e786a10cc614a459f48b9858a0cd458845d9966214a458285d9168242141e781288bb314a42a686a90cba1a8431b86210cc604740e985d91f4a28844f283351f4641bc162831d02a222e41b845e99da2060c76182090bd12d3e19c8b4e884b2dbc58284250a52153c3508637129624ec8e48928964714a42a78b230d4110965828529084a153c350827f1647198c5914875818221d2582cb05246d2dbe13f8424969f13047aa4b05960a2d3c5a8c6cb0ead2d3e5988b058b8a2c125a2c2fb0635109621285290a9e1a843318b4516812c16294854d0d42198c5a28b0090eb059c1f9814900d60abc1df8fcd0f6d176658289f6884b14a42a786a10c92198c21285d90c6e2d3c5a845d987e6059c15780c1077e3ec41a281430f6e043415e8fc7142a37644f244258bb2109443a4b5193ee281c8e489e4969f198c27e8b059a16277243ac52913ea28841e789e2884b2c142ec85290a9a1aa432e86a10c9221d45a78a0713ca10945b74b4f8a521534354865d0d4218dc33184451f0a2d441248da316e227c41a7842513e52c1605685290bb2153435086370cc62c145a78f8496e315343508637079e3cd44ef4b6f9f2228522ecc5d916de28822ecc5290a9a1aa432e83f501822dbc503806f0b8a28c419d86030852) (ReplayFast.packedGroup 6 0x33740748ca3029a350c1be8c87065a351c19384211a820c3c74a402d9a860df464380291a7a0bbc0168bdf0b3e16cc6a285a31c9602dc1248cfa8b470df4643809117e90cfe6a288b309c2350c040837d190e00a46038d3f064e350418780670b4618cc19f8d43065a351c21080fb19b9301e6a18c0705d234f2603ce2b1167350c5ef82ef1a7a13840408b9508a60c9c1968d411a8e3d44187859f0b4616ec319833f083e03340c8847708da11fc038c2a9078a0dcc038851a819b0df4643838b0742033465145d597be33ec69a8a91116517461908d3e8b630c8419191b28b430df46438091025600a48b385b91bca16c42d080b6896f328c0489036861b0e44110cbf51a89001e1678d451a7a350c00382ef01f62f7a003cd451a7a350c66e8c03064e2fd469e8d431a820c3402f808b083e0df46438049029a3a546238eb1023a088471d85d10baa188c3198007067e0cbc25b8d4886fb301c69e837d1a89303622983a11a89302e6a482031a69301e6a280f5057a2f7c1778c0698130c847d74c079f5e0c846a14c0385de2f7a5fdce8906852fe65ef80471a6a016419783951a9233ec5488e5697eb03a46514bbd84e634ca1bec37d059d2c7608c87e095bf15646b54a8987e248fa260c45f0c7a13024edd27101a9238e29684b51be1232e0418e3a82ab366c0aa8cb088e3232c2ad8471105a1212465c43d01f20cbc20789a890ff14cc29589da90e3354c6b681bb180920b641682cf086e0fcc438823d1c9621fa438c82d10e2392c167887f865e2c72438c43707e6449c21e8437065e13c441682cf07d60fcc2b080d11d62015c0fd80f900260044267855b0a262ef234cc3ff0d3217b22d0c5a1050a3ada429c05d1d3120be1e3841c8fdb2a2454790d31525078668e8d6503c2316a2c5c7ed0b1621fc64b88708b17214c43f88e289bb156c29c848489af0d3c2018ea281af0eec06b40038bb6000c1ac83550a32135c873811b07ea101423f822b078211fc1aa800306ae0d4c07682d31d0e01140d68343083a200c4178dc31a5a3264124865a89af11fc28a88c10456137487b817b1c5a07cc26b8ade80070fc491f88cb0a22059c1ac916b08fe146428a851f0b1608ac001817b03e61d5a465c51122d6145420783211d0e00be192802e908b232c10b884496bf2d7c3a445a9809a017c2d44be383fe06dc8184be18eaa49cc48a818911192f3e2b0822b03f52bee51887cf02be2bea365c51f07ea2f3c36591b897af09fc0c68820979f147c1fa8f1e979b2fbc5fa83cb17a12f2e77a851700e92f262228dd920e6192a5e3c2c71f3e3ea4230450d82323fdc286827c978b0b2c1cf4bc39d0e3d223d1c6a10d3e19246ea87a2950b383c75d497392e605e24d6ca85135a0a344f24bbf9aa206dc6944b5d83de08b2460c47323d9210646087e3102e086c42048c191822d745064bbd8236429a460c21d11812ee629e855a976b32445e782eb191d2ece1738d8696ef229c5a4c335066e235a453cb49114d16ae5bb8d12847f08fc6fd458b866216aa08fc3350b1500060008c3505d2047c65f811f1ee631c25cfc3fd1c2a38225bcc179173d2b061f89232955742fc35d4a47806e03a452347d38fa625e40598aaa8f930fbc08c827d0f923a12437d08b10d5117616f845d213d201610e821710dd1fae4028b790fd520160c5818f10091d6e5608fcf031621920d2c4bd034a3cfc3ad4bb19fb60c2a102c2c7040a18b20f2c1e51e4515e65ce85788a630d1c2988f94975b14ac16f83ff196d28ee72a900692ff28ec13f897e974f367c4ff4a45948a09fc4c44ba5868e0ffc70e4ba395260b2c5594b698a862da252cc2c714b12e8619d9216973f3d9c9324b9d84760a443874b9b9f8e018a5ccc52322a52e5e861806293a7002c4e94b7d85920b1c4ee4b69852209825b3c11504f92d5e05f801c96830634031486790ce2f0a592c01b21552be63ab84b1097247045814ac591e60a0c3b04a2b839e0f823e4c2f91e351e8e8068b691f651d7e51582830f91069679b81a50cc116d609485b504fe16d4018828f85060a3a2dac75f050e00c42da875f047a061448f919f22d224b448b4791896247023afc5b5047a0614018879d233e1e5449687568b6b08f40c28b7d1c350c2614187a285ab067c4b8423d847a2d5c5a0823d825208f413f8283051e41ec8198d0a847b08f459e8757058e49a4807907b0ebe421211ec757172e0b543c88969210a1d7c83d823d21c20a4446981c3061108f683d823b12d242141a9851f0a462d9c57c85b5047a0af41da4309858e053c75f911285ab1d5c5cb830902d641ec870852315f20af416582d521090dbe165836e861308ec5928ef50022046c91e86b108160c245624b97825200c43ab84ab206a073c3af8211210a0b2c7e98b03249a49440be90e109623b3c8654b9388c6121a5c7c28b231d2cfe4a2896912652a86164900e8e17110c385475388862a821aec51d06b919f61f78752838f0e2c0e34137841e04da076c0ed0cf9171e29685c690cf0bac5de475f964a2cfc3af801110ce1ac428b811b1de910463318410971b06348ad4b838a3e2e0a5c5c51f07ea0b625c2c28b0962463a247c4b5091d2e0e2558f2696f718b45bd4b7f89723e7a5bec6a1058e456a5bdd06f066a0b1c68583fd07fe0c546e082f096f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3754350867912de42541f0823b1e82018a18bc17312de118c489831712d61174816909511fa0f8411d80631e8219e434482950819117635c858d062e25ac0b9896f16fe249a18bc965062e1ff40b9896f0a56244c2d0825500f60b2422e894887c336ec1459190862f244c3b6891311fa05cc4b787fd0582018c2d1807b12ca0b242218dbb095a14ac90d8957069217740e7822f07c105ce18b896b1b76260c0b988fd00c6112449385a712ca3f0c33086530ffa18042df84b11292106c8c1417380c6112449385a712ca16bc03d81730cd218f403d909f0b3d16be2ed85a792da14942d3807b0a9e1a843318927054625922d3c31712d6168e48985a19b7617143b643179b7625944938443066e0b1c316920b0cd2198c25884b30c621a2403184eb0956073c10884a30d0a0be403083168af314dc2bc459f84aa25222c1c41d0cb6343a26dc927099212c425a896f09b613761488e0489b71114493896d20663f0a264c4452415131e489876d1b76249c2648efd14662e7414889c511a63f941fc810d00c6255c0e184c6899336ec3fe84e111fa13ac344868b0cc6178432f84c912ce06fc90884d9830a018c11590348993249c6dd892d00c6342c58744c78962377a25bc79b10b1120610c821b104d11de0c684611f1a092a234cc930ab23262229c55917cd10560c68f30881b10542734207840e114c20684d508a510364a7840d07d62464288800f07c5114e20683eb08d20c94229843688d310348c1848088a70f0c240444b896a1a62188c9610622254a203c4db13790c461888930877f1efc24f438d84ae37721bec4b90e16473c272437387e209a21a8c19504790cfe2b98f33200d0c4663e8062858312f4160920522090c3e19680d0861b2f946aa81bd1a050c166888d1a8607359468e81bd17ed0c06219842d105a13e2168c22502150aa6218842d10590a9645284bd1145063e42d87f10fba063c40642279e5a2154472818912f108867658504842b046425a81d10306070c17c820f92a209f2104c0611f6d05968e08062824b13648e04111955643a2066c3490f4502e61458fea816f067c003409381661f02045c525071a11a2041c06b03ed02068d58bf680f724e44fa407987de2c72038c7f90316218a033c52510fd00a613f87fa800f001c03d8d42800f001c69e80791805001e6a28067000e0e2c1978191005233740728067065a351c03c8bdf0642350c0438d4908c60df46438023008e024c6a0805f1946056404080711a6a138c1018137165634ec54882731d3d02060ac807917be021c6a480470126350402f8d331f5a08247ee85a70d06188c26484c308060cdc18140719a92019c1968d471946056403c8bdf010e118c1be8c870046011c0498d4100be01c469d820f026e138419b82270bd6074c3408c4680e308ac26891950525001e1be8c8700f22f7c0238067012635041978d4900f6350c04380071a8a0cb41d08d471946033404881590b7216ec7a588530b3a080c6998d35044a074c0f38125188d001e003807b1a86019c03c802919ba2e540c8847708da0cb46a38d4500e211fc1e086ab01ca00fc6518c4702b208ac5fc400780f6019c00383bf1a8901ee19080678052337403380e51a89019e0338faf00f300a40408cdc80cf328c0338d430116311c0148cdd0106351403d837d190e02440498d410052337402f843506860c8c2d88d4702b201e4722408b80ce350c0148cdd172a3aec09e8d45086a2fea041cbdf010303ec6a24067866600a466e80811a8900a61be8c87017205440338d430052022c2108c47010634f475d811d02ca174c2dd81111a7e02dc25b411180ce00a462380831a7a00fc35640b780ce0444229408380ce00a46238d4305de0d42033c06701062f7c2e8830d0171019e0338c09016e0882088c0e91a8902de0418bdf0b4202da041c067009e302203cc4f709de302a033c15d06fa019c715810080cf0aa40498d410172054402f8b951c562f7c0238079198a019c1e390ef0222232c20f834314fa3a22033ce2b17be01e46628083008e0aa40498d410172054402f83211a7e019c16f8111119616b420f83ff0d060d0c27084ef098e3522033ce2b00f2331408880931a820a947158bdf0106011c15480b902a2017c46585a90b4e16bc20f86110c4619441708305080e12f4033834282230c946a4820f04122ef469d407997be020c1be8c87008e0aa40498d410172054402f83cb0c8a04442e485c300f2173c0b182151cda34d2154c37d190e04740958ebb188d08ce1888cba8173351c19680b9005202dc22940b98646351a05bce71188d00a61be8c87025600a2049c0931a7a0c7c6a1832705d234fa049cd4506fa321c04d8c47064e0c7c014812b19ba020607d845280cf13bc6a4402d89ba1222014c067005a02041be8c870052024c6628091194601145ca8453181a0aa41ca8d4505ce391c1b985f48103019c2ea833f0455019e715802c805335140168d4301020df4643802900ce2f7c05b8d411ea2167c2d980b906ce0b3a05bc067064e114a033c02d057a350c040837d190e00e407d8cdd01d2328c2d18d3f00ce350415580b700520b4471a40b79a8610841948d4680cf0124040802900b20c3c15280671976167c2cd85b30b76160c30680b722ce08cc180838f0726112c7ca45a381f6) (ReplayFast.packedGroup 6 0x3c02f80590276319c02e8c4b04ba09cc83f8c5d026a14541838c3a82a700740a9860f07721c2414686fa801f007409d805b00b20c9c19581cf06520c7c24a830b001e0ac420c8c2d18560ba46184419803a44dc210432b803a04ec2d2832b08320c6c89b83290616003c158842189da174424d4419a26e0a4a195c05900ba09ac624431b8656463a183c05f00b2159c634832518c6108414b8708803b04ec02d805900ba04643d4825d184e072c2a480bf060e007209dc13b0636106431486e6883301ac20c88da8c5301ac377851d00b6017c02e9137199207ac75286a50c511bbe77a8243080d18a602d805f00ba44dc6648cbd03ce332c14d86ff0e0e1c0c3598712863704ec02d805f0c5212b42e2921b0a2a0c6c38f871d0dfe1c6c77483fd0c9a193c33b86bb1da23b8439086f704763bd218dc6e700b6017c02c831b0e5e01ec76082cb1e290c6e18d870704fe1b9218dc05b00be016477483fd0c9a193c31786770d760c6c76882cb0e061c9c7708ef504761be2373c70d04fe1b9a314c13b0dde1bcc37e860f80b6017c39e87370e4a183c7698e0f0c5242a439446fd82761bbc379806b0dfa1c2413f81728dfb0ee477a84ab039e145c12189d28773017c1dc871b1f821c82379c05b00be1cec38a87430e6a3ba41fe864d0c9e19dc35d8ee10dfa08ec77a873e8ddf0fbc09d806b0dde0ca446d46ef87d20d8c1b086508773016c02f80591d9a0ee431491030e651bb675580748ba3183c2e8871504fe1bba307c05b00be01643a187370e5a3b3476a8e648a2b145438c45d180be016476683b90c52191c395451584fe1bca006c06b022a073c092800b001913b628e805f00ba1c2439c873b0e7a124c33b86b923a61bec08c853d04762ec224dc05f0e461c943908fc102321c6a09dc13b0a3a126c2b1444189363c821dcc05f00b201747788ecc87631c1c38c82070e11053e2da8031034e147c1fa82d9051216d40d3814f111621f4294854f0d4e163436588d716ee13ac10e85d0829f0ec42238529029e0fe401883b90a9e1a8435386a90cc6188430e865d16f645f21dcc2c71fa6236447743b1851216d40d383b1113e0ee41fc9065113a0fec707889a877316d41448031076221dc44f81a70a520fd428f8df31e3e2dda1d8c5b5034e0fd428f82d900610afe28a86b0834f069c276807a834f13b414481a7134a373c35082bf1242105441442bf934a373c353858d113200c4528817d14aa0cec3c884e4834f069c2da811d05120b1c19a85531fa60ee435086a70d520e2c33186210c3a197415f8461063a0bc47d1807d0056019430782e0834f00c414483b1034e27744428991058e12ac29483351fa615444fc86a10d4e18842208315130a27f20d3cb7d034d0ec61d881a700f51af676486bd1b951b6613f89228b971b2c24443b984fe00c42da81730772172c4918079124a3b2483486bd821a0be45e545cb84fe44ec2a7869f1baa00c44b4893511ee43a44a2892d1306172a066c4ab00f227841fe80cd0a2e08e22e5c0310a962b9c27e833912d23d54376893c892f125c42f43b9a2e225a489f4289850a1af42e585530d521974353858d0512074c2a5828116621b6c36c913f12d2243428f83f51e3e0ee427e46bd83a61d5a2f4c975129624ec2f489288d5b0a0c35e46558942383c32d45a18caa1a2c20d85a08d572bfc0cf89cc8d1b0cec19b87a10506278a345c68b094200c2345ce0f224d1a065428b088cb7449c22ac5b5160107361468cec801712ac22a81cd001519465a7801c8c67369c0cb44a19dd60cb42f3400b80161282311c7eb11c118060dc8d228bf32d542b145f7871200e453841c790f6071c56d45eb872232ca260c6010e9506260c68189114105d60ba81fa84b30d4c7a642539e3a0652125c18d0596092c2fb85f90cce1302038c25300e2252a129c18d0bd5031e11885330bfa194c8cd825308d60d1406382588c1b3a2406841b585ce006c0da4601850e1fda2fac8ff01661e0a2f5c189117915de2a182911dfa0cc42bb45e1a0322fc22eac19f135517468e687e68b9f407c31d45cb850a05ca2e4c56111a9083e08c820e8b873e1403145bfa22e25da2d9c33b1f7a3eea218d0591f524782180c431060116c659282e68b5f0ffc8d645a785be36da2d1c2870fe516863db82b681af09ac06b41058a1e04122cfc32916e113f691b8988804b00942e541058a12041206ac2fb01aa397c86044db86f60b3a263c4630909117625584418b1a18bc3338fc3058e11045b74317888a12d490541738ffa25940b98063062e25ac22e896f096a244c10e84db09ce23f43438dd523a511763fe831712d6249c489821d066e131a0b9c9130eda249c22e807b12ca0b2c0b98967089a36ec18b896b12263b5c03a84b105f21ff410e84e7209a1a240c286211c1a068a22ecb8b1b7511268e991050f22018a1f0c68d22090c5e6dd817312ce05f4031831712da168c03d84fd12c90c5e0b9847f12cd05ce231891302e625bc18b896d1bfa1a7c6ea83e111fa44142588dbb00621036149918e87c336ec206896b095a118c18b817312da37f4350867912de244c224806307c2375c2588dbb0476073c76b8ef512ca1454284850f233e06140fc876d022a01ac49f4449889212f42488dd703863cea206c463062e05cc4b68dfd0d3e)) (q (ReplayFast.packedGroup 6 0x27dc22184d1140212e424544d1826227e44fb845d13fe14544c8445d93ee04c44fc89910a66153c350866316fa401a098c99104aa27f409889ff0a52277419b8f5508ba4794442445d84aa27f44fb813113fe264429489dd0a9e1a9c22e8030826320548ff89f7026201ec2688a010afe27ec28e84ab0b023fdc842458193ee04c403d84d1140215fc4fd89910a5e09544fe833b13e60ff43c88df68aff09544fe833b16fa0e7a268c25513fa04c403d833b13ee2644842890d046206344ee8343059e2df45e38fb708ee12c48b88061015a470489b87a913f62d1c6d44131a2e204c45008815040e27dc49689fb121a09544fe90d10cd218c44ee8b7d168e47ba098c9f70a3a13444fd91ff09561f0c8a285651456073c121813089a309544fe8445096a122e90589dc88b747044fd4255902a27dc2c08255132213444fc8443091627ec22d86610bfa194c4869171102a14cc7038b85241d145648684151029122e245857f0a2a01bc3ac4515895a15fc12a814f13fe147426889f92042161c500908507de14522c3c57f1f0a19846ea807b09a227e48e283f907fa421489789f284ab13444fc844304aa46744ff425589a209544fc457f8afe20522c0c18d121915fe2bf89ff13ee13444fc8e37121915fe8b884ad0a3a239c84245718afe3e12268c47f121a27fc2c089f7102a0634890888509a2280470d86a102fa198c7c289fa89a338a42b884d08b031604714829113ee053c23f89fe8b0324342c089fb02fa45ca2c0ca01121a27dc222847f0afe42344ff457f831a205212ad16b04a910562218533082a17fc3378e071ff6483a12ac07b13ee09544f8820513b9145603d89dd121a27dc8a18b4713f60a144c188848a132d64479450389de0c8c2ba44ed8676108a25bc21d123d032e19d84ea801f003c0654025801e0092153c00f054d04de0078136838b003c0e24073801e01ca24dc00f1c79125600786048927003c2c34481801e15fa067c00f019d114e00785808897003c2d64441801e38c2210c4b70902225c10e87ee8833333c66682eb17a10f5619d8dda84970b2c0c6824b0a02140c22f90fb06dd0f4e927897e877312f419f43b1858e2dca195c3fd080626fa000c32b00020892195c0010656244443281950eb61fec10b87bc865700048d7430781a2156426240018aca05fc1d8800104d60c1a000c565077205fc23f87c7065614dc28e84d5060e40842ac83d30b8a05a41ea8419000239c475d80d0883303cc1bf80d0800300049168e2b06b900060008dd107090f563d887bb0f7208143cf43d3895a26a41fb8e7101e603e47258b1103f10ee62b285cd02fd0ec629b8b7486bb0364081432b8aca0c2c0bf43078aca05fc183830b89de490a183c3ad226e476c1dd8565059e05fc23f87c7098a39c41898a5b14963fc453542b1a23e2562109c27f12b5064e0db8d5e82ff05fc4af827f02c105fe0bf819303b7442c49b419382c209fc0b081db143e05849008485125a018c7e486630d1249244924161903205fc50f8911221606343218161140622d41dd89e106860b3c6e98a1282ff05fc109819310ea431a0c9c17f04fe284c0c9833b02fe20640c683c113c20d0c1638dad178634b2109d1af02ff064c8d18911042605cc43a817e842724443fd821d0a3a0cec14184eb0ed61a241fa840505b2198c15e8b9a83b708743fd41d7908a286a0c9d11d12bd05fe141876a82c7478c3f2888882a7114c5f4410b9d16075c0ed8d0480cb003c0a6809122ce39142dc85bb0b3a174c032821302c502ee57b8849033e272a02fc9f71402163c4fc405d8672112a02dc2cb1e2a45fa02ccf6b02fe06c200ecfd51f01003e00790e30176054c02d864900b20074007805d02e61ab470780790dc61af4372405d9706016202dc19300ba042c02f805b0c923b0402c871b0dba0a1c03c86c08217007414086d080bb1b9c310810b0c92017402c801d05020a0c36980790d85064e00e827f0dc1016618586a10c421b9c0c9872100be016468041938dce003c76890e50cf5054e13f801c817702ec00e405d803a09fc02e410b80be0164786405d80b6017c3708ec10dc9007636d906302a6042c38a800f00be017418586a10d3e19e46ea81930e32124c38991910516375c84a801c83270c2c350867902a62e743898ed10e19054e36d90630e1a003c37a85290062016c02f85b50a9e1a8432480790e0e3b041e98703069e383c382410b8db6064c0a986bf07e60ac414286cf05b21424019810a85631b6c0c9870d083e054c35f800f00b6017c38982851da21b3c33d867f0b8a1a8c32787031c363b041d8419383261c3415886da8327064c38983070e190c2e2a9800e860f3e1478c8ed083271c240a986bf001e1c340a782890d9e08ec0c980790e1e1c64383828b21590ac60c686c684bb45ac6dd413b94660f5477e400f801e04ec35f8153850e1b6a09dc00f04fe1ab200ec7910dd1003e00786f1001e09fc38b400f8882003c00e80bb8502418c366401d801e418c36d400f8276017c02c800f003a09ac62a401d8276003c00e80bb00b2017c02e8c4b04ba09cc906805f00b249bc63240bb801e017c02c813b18ce017462581cb039e0974139907f18ba09d4158926b02a60eec18380bb017e14540a4856718d20cbc8848c54860f0d7417190f08563) (ReplayFast.packedGroup 6 0x383c1ce8924873709fc06682b104aa249490087c30992018a158c27f005223ec066916b019a09fc0008a1f0972256c25a8063089a12c43fd821d09c200a447d81730b6624dc8e08fc5045a06543ad8582805309fc0149196842712d40314029856209fc4af8029019a000450f828d04fe48a41cd84b1096a0594109439d859624da1cdd22722090e3672d8f2b216d0ac601480cd0002287c15882c10302480412682550562118c0d9819f019a000450f828d04fe0a4c01984ad1d4a0b6453e83b11a950d4623f895a8563084c23f80cc852f116c0d140cd84aa12240668a1f20821b2c0d340cd819a447c4ac80cd806641040668031091209540a783f31e3d076e14b90a4819b0ac406690410aa61a84331848904aa1b2c0ed92611531033606688ed006609540669041091212a4473888105122312066c0330912095406683f506a23c7c5754351806609540668e0f091212b4820855306a2239c1c686a90cba41045708abb15ea42921a8c033019a122412a83f51e3e2862066c0332082154c2448255208e0d4450a8a19011a284c4b480cc86a341042a986a107360e34536835100c50e362448255095a41042a9869f1baa148c0e7845b232207e4145818507190e6e13f895886a3104454d42f58066239a170c4b109720f4a0ebc3c11b2d0586546816082c7058c0eb425584aa0a1c8404255a18e1daa0ffc23d030a154c350866306a22c048cf8f85160605f483d404da45e1152024c24d08a900ce0248e4b009200cc2af855d1ce2015c0fd803504aa03fc07c804d17222d2c0ff8b8684ab157401981fb0092157c5d78b890bf22d0c07d8b8103ff05243a2404d809203fc026407383fe17ba026c0f316c101260268b29009a2cd4024851f0a3a01cc59790df165a0ba4599842f078a0e7458d925b09de2ce40198b2704060e2c07e80f7163e095458c40738092496c019855d00e610bc84b40738a3a147c1cd83c4809b0124196804907f2147428f82cf10ce013417782eb0f162f0421790111499013628f82cf00920c8c27440498a3e01240268073059e219a039c32109a5013692d84d3009a141c28e851f0a160d041908b22809b0124269851f059e2ea417583211755012659a8b370a12134c0248b1b0a3a147c1e28073165e0e4402640738a3e14741678b2d0f160ccc16d80728093142459b804909a501ce2a9901505e901261c58b1b165205640248033164e496c07e80f7163e2c6486b85bb09de01cc59c404d965e01340198b2724b6147428f8435059e2c7c5968151054213bc59c80730c222e4c17045098bca2cd2274cbb717760bb459644d3a4b6147424380330aba134c27c44e78bea26da26ecaa701661f3a268ca65155d00ce92d80330449007600e8f7a899b03d407d8e71018911761fe845c89970874274448b8cf6120e1a4889088bb0d247b84257a322116c14581a304ae3eaa22dc06b04763bd435881151d550f561ea8172888312d433d86b7119910c60ac83910881069e0d39236880f00c42a5892d09050db603586ef022a101a0d3c5770062260c1b681a71c150efe4f2827f12510db691b823596ea075629f8537090d047e08f854303aa117413f811f03aa150c0d3893a83ab150c08f81a70a7e150411a84e103aa17a44b841d5823e150c0d38b0f023e150c0d385210aa21a8432486370a820db4731827f03a90db608f8543034e0a1c2a0836d156e3b2c3d9436d823e150c0d385210aa21a8419e863723910cf613f89e4846b150c08f81a7046a0db419e8541068e2c5a1b6c959122a3b2c843433d823e150c0d3823504fe150c2a0833d0c6e0db40598a151d961e4a11ac3490a8600c42a085370a42154435086370c920dac58781d5046a12a413f84fc846b1504287827f246e252c26683be83ab279450383fb1392372a08fc53703aa250c2a0853712a605cc29f897f023e24c20eac1d50a6e445a0eac1d5046a14dc41c8541108608c441885370a7e25fc22185210da908d629b853f12fe15044c382351d96452c1a3908e83ab14dc29f897f0886150c2a089bb1386132c4d9410b9d16042c0ea8c4c84ab024424a420181fe291a0b5c5090fe5056e504827f129904c613f808d84aa27f44ee8131011627fc2a986a70b1a1a8433c91ff00be27e44fb9085011a01ec0cd84b10862470450089fb11a627140e18b471d8502364fb808b13fe154c3508663011a27c4486815b0ae227ea0adc13123fe056c5ce8a0082b747fc0ad807913e5056e04589ff0aa61a7c6ea84311e25023612a89fd0262022c4ff85530d4e1634126870102d628042188ecf09ca375c81f8201011a056c2454431a3fe017c4fc825513fa12c425a845a811704c4533813122d6017c4fc8a0123fe095448689fd102a01ec4fb818d174204944fd405f93ee04c4126825513fa110c486843113fe154c292919f1cfe0a14353858d00be022c27384e5011a2f8c0ff85bc80bf017c500890d04aa27f40988285110a12cc5ce89fa8863017c5008131086212c426e443180be2804098825513fa118c40a84310af2221202fc25513fa118c2b2851509a2017c40a451584aa27f429584b91ec6433440a44d184aa27f425c84d10a2a1392268c25513fa12e426884e70a2b1a24331890d219e2052268c15b026209343808201011a122e759844a826309544fe813113f2))) (q (q (ReplayFast.packedGroup 6 0xb3c1bd8397091101260578053008e013c0c682c70092349473688031a323a1c73c8de71a621274690806508c6055c24484e1026e03fa0abc463059e11fc1a1831f0b1234ac65081570b52184472680ff864634ba057c18d058e1184334861f06660bc2032c48704d606c2024c18d058e1184334861f00ca063416384610cd2187c199830f031a0b1c0578d13009203fc104c0e702570c8c1d34049831a0b1c199804906e6122427984f7041207ea057c18d058e0b3c1b9865480cb0ccc028c2db05e10126207838b031a0b1c199819506e6122427b80491a262f6c6928d0700a2014c07b80fd01d6320466b8c9d1f6e04ac0324049831a0654163840f06e60b3c2f38e0f009202ba1b9c37308fe0d0a1b9c373076e0b3c692440f831a0b1c23086690c3e0ccc0ca830f85ee121c242830f1c4e0b3c689430f866615648098d251d0e06ba076c3c307e2103c56080ed061d0c5e43988091212247c2f18980842b35fc6bc83cb199907d68c3875683bb0f0c0fa82150826077210ac42b064a460a0fac3c30826297a0eec4712305002e48781f5141614240058a0716da12b44ef82870f1a10d417a85c50002281404682fb0d6628441fe81dd08fe056a0fac00b16da12b44ef890f050e1e3421a82f5130617140008a051422384c046400b967a002c505850903ea264c10a8a671421085650389df062e28320fac90f140e002c5058445141a277c40b818d094a434434486610cd619b42fd9115015a07d450884b5042a123c4bd800083eb002c5058a07141a43443348631094a1a2432b89df0a1207d45028339033612c48c183f9084e05747fe8001058e48220faca07141a4344334863113be081c00082fb0d25002e5b6850909561f0c50281cf0016243c5038a0d16da277c40b81f5094a08443448614882b11fc20a815a8a1314243508a07121e129440b45098aa6283a252c663094a433c0ad44a58a1228140c686490cc63e141428a0b110e073c226892d0956129450886c505f213fc1438fb302c61e32284c509141e06343318f85050a282c44387c3167514260c686631f0a0a14505888702fa073c49684ab238228345088b990962375c762828b04222bb2019c0330c19141e0198b7889d300cc4b9423f806608fa054c03301510b6601982d889a700cc47544c980662c1223ec0331fb5072601981c888af00cc6f1445580663f8a21ac0331fed10be0199262883b00cc3b7440780663c7a106c03304190f4e0199238879f00cc35243c58066458a04ec03301390efe0199020873b00cc463439b806644ca15ac03305690e5e0198e8886fb00cc34e4179806605e21a8c0331bc10b0e019851a84cf004c00a845684ab2be427241d7868613120d2c7a10f4e1f120bfc0ad22290256019856280930254024817f0066053c2da803111d6111c29491fd079e45c20bfc0490b6a05fc0a7847d009202340a7817f040e06942da83cf115e2a844ef41a58a4614a44d1417f8092000404a81a7011a486431e86a91c36373c4d14095809200cc0a785b5006223ac43c4049812a05fc4cc8049034a383c50341a582fe266429481a51442154434f863f0d42192402480950062075c7a2800083af0fec1a78dcb1c3a180c17c8a2d0b6e28c20d2ce0b012a05fc4cc8875009105fe1618049012a383c14081a502fe0254024886d080e3d1446888bd11c2448c00041a58066012401888eb1c1505fe7058b0105860254707857d006205fc146922082ff153c34f8dd504fe2c5c03c89790002100c70b40958a96069c0188b150cb6382c03c809500021a8431b8267077d058e03c8000812b386c04a416182320002066c267000100a6019904680030334014825500020ccc2ca8f53142500060148a1502c6286c0148819019a05844ca817f01160b24000853b077611fc50b89110886067c33880c70cc105fe0b08029132a033412a9187122211fc1a28987142d00060198029140603340008a1f04aa2a344e38a1282c700a450a81a503ae0af4488802902fe285c0668001143e0e7c50c844d09c220640c689e1242a2f1c3eb816283af00a450180cd0002287c12a840501162a345098f29064616520d2c029142a05fc50b80cd0002287c0d2808b05920e7c50c844d09c22064488818d242a1ac40b1417f89c203340008a1f005209541be817f072e075c50142b1872236120ebc2bd2456022a0bfc0cd02fe0b241cb41a59c1e09520b0c0291032058450b8911019a45ac1358a13142a3db4000818d1406287c20e83ff05be36242d88d1a82c300a450a8029019a058423f8a1a82c300a4066816122d6284a0b0c4e1019a000450f8029083e0cec0d28a031eae10740b0808b04d6075a0d2c029103203340148255034a383c04541a5805203340008a1f122206345d08a1909c209542d9821102c6035e22d8684805309fc4ac8029019a09fc47d916b04fe465c019827f0562257c06b8063005223ec0668001143e095411d902110da249449b8351059612f40d29113030a070c2e4827c81af00cc014827f11f605cc06682b112be000450f825508fe256c140886505b217144928937054619843348dd50cba08ec77a85af026a04e406b8946856309fc3fd802911f603340008a1f04aa0ac470c86890d0e198c6ea839b02e617b44a3839d232e095e25581cf04ad0e7612a80631f8e) (ReplayFast.packedGroup 6 0x10b4099c1d50ae904560b4886d130615041aa85cd04fe069c04683d7001606342bd40fd842205741c9829d0b9a182c215865d046a05a40b98221244a000206bc4ad01ae036e17a848e81af035c019823b052208440ae828b02d203f42a08201072605cc1aa886d053a0e2c3048f2f0c9219e41f1842b0f92462400040d785220a2c06b80db02d103f611d84ad039e133c61486911dea1ac414b84a3035e04542878eab006e0c7c87983270c26034206dc54110da09fc1228427011a0f5c1c6850901b6130a06bc4ad05ea125a019c0d7095a00cc0fd80f9091e0c04342886d06aa150407780fd0f5208a4000804501e20ccc28d854e81e313e419780d0806703c4180829101ae123c09e845b026601ac1aa886d1d2e03e407e81cb0066150416780d1065a19f42909213000100ce19082cf006503c613680d781ae123a070c36d07ad035e180816f0526035c18080e101e20d5443681a9086241c400085410a360b3c6bc8d7f07920bec3b3841288630cb448242b9840209fc12241a986520ae2078c30101f621b428d82cf1af90386180816902de03c407080fb06460c7c1909071074e06a2078c30102d205bc19283230526093443683210a360b3c6ae8d771b0235fc54b8beb0406039407880851956323c048843082df12b42e2811f02dd0c062568301077d153e7e386690c6218f490492190825152e436848e86db09fc1f1435583020d52018c03106d9134601884d08a8300c42df42e180620b820e3c031038d0c4601883108a6b00c44bf45298062162a293c0310fd906a601881a88a4b00c45d1452380622912290c031174d147e018925c8a3b00c444a451b80621e2a28ac0312171142e0188ae889e700c450e44c3806238ca252c03121b9127601887cc892f00c4875448f8062449a225c03115ad110601889c2886b00c4564442b8062254a213c0311451104e0188a56881f00c44d943e3806224c21edc03114c50f5e01889ec877b00c45474397806229e21c9c03112390e3e0188906871700c44a143558062290216bc03113410b4601889ba857f00c4427425780622c1a122c031149108fe0188a92847b00c456d423980622c2a109c03115650806018898c83ff00c43bb41db8062201a0d3c031104906660188838829f00c4558413b8a860a441eb8e29047609e41df83dd027608fc08d41198062263410984fc822f175c10040cd822e0002057c3550001025e11d82c2806300c42a5848681131ecc0598a94809b0134474821d111d013610b8219147100c6018844d0d6200c4226854b05a21222018c097246e00c41f983bf009a382a018c031015e03342a9823b0d3e37540a780890002406c1f7811905163be41f3414f809a488a044c6a3009a0ff40448c010472053c7078a5d05f62b320a7caa505f6293a066c0af009a2bf470d86a10c6e01bc2568a73012a17141f780cd00f502be02681a7012e48dc2e28e0a812f2c04026c5530d42198c026905d03b6053c04b82bf00c6053c28c80af012e0afc1c5855306aa00041a9819904fe070c00588d30112290a0edc5530d42198c685804c833301342a980af029e0d540008097057e1a8433c869f06a60d140cc844503fd06667c0806304fe091400585270b09053e0cc823d015e03040ed814f015e066411e85530d42198c63b82bd1f8e07fe5eb806283b7025c0cc823d171602ba0ccc5530d42198c026818520b9053e2a986a10cc6118415e80af1f0a170c0cc8ab520f50136026814f0062154c11d86a10d4619e40ed844505ae0f6c84d41db84ae053e057854b0caa053c36c89de829f025c25580af1d4e025c25580af029e2e7411d91911dea0a2c8058ea5021a00048d48ec90ebd0136057809703b601340ff85b5047a154c25081850d42198c7c289eb164227bc4ef89e913c62afc8c841ff83b627ac05785c5012d076e0ed804d815e48dc04b85c50099076e78280af012e0e3c057854b0caa386c354865d03fe298453b81db072507fe05786cb03fd0e4e5308ac314ed0e3e5909236815f02bc1c5c5b50062025c269814e85af148c2204257830227a2057d2370aa61a8433180af030a0e2c54f85530d42198c7c2869f1baa025c09482d704ae170c13f89e88717154c3508663015e06147c280970d3e3754046908505ae09fc12b8062815f154c3508637015e000490c808d071601ec1c7827f12410e3e2a986a90cba1a9c30e86a10c42198c5bd82d68717025c014823c815f025c057823c85af069c16b827f011a25a44f742d7834e2cfa144c3e30001025e3ab809705121d5c1f9854b05ad0a261c59171051225a424b438b8eae152c2e5437b92e209fc5164373a4b21de21b6c9d713aa43f44d941f783ee09cc0a0430f99ea36f216bc4070911055e0bc8196826f3ff400040ff822a073c376822b010502be256843480cb0db40d1404986f20b5a007c18d058e118400786690c3e0ccc17b404784fe002a007c18d058e012400780470ab21ef468984f701fe0b3a023c18d058e0124007848909ee341c167837b072d003e0dd8049031a0b1c0578053008e01946898cfd0ab2121c244846308ea138407b80fd01d6349c6408cd7193a080c0a68091092a112c007838f07261a0c1188535098501961088049009e3a1c03284870ab206bc5484065859e0124032847f01ff0ef41a140658092)) (q (ReplayFast.packedGroup 6 0x4ee205800082571024000411f86c2000208cc363000104461f7800081af0fb400040c987d60002047c35b0001022e29684d6810b09fc1474049855a0122012c085004901e603c8355003a017c27e83e30a82022c0b98339011e000417d80c90d16412421540c987c60d5400084fd0672147c8c0408f803a023c20b848e811f023c215808b02e615041f1801d00be13f4064838b0a3e46c2064cf45091d023e00e808f0a7e0f8c03c835505f20bec0008393050607fc21288b707de083c28c809503d6072c20e80bf0f51023e00e805f09fa0f8c0458173067201e41aa8541088a14d4259808f157a436428f800105f23dfc247408b8a820f8c03c8355003a017c27e820700020bec045853509660b1c7da408b87c601e41aa801d0a82111402f84fd011612c4905408b803a01e41aa805f09fa15041f1820700020bec34d8fd107f20c44326862f0d25007604584fd00f20072045c3e309c2150403c8119011501d603a8963089a0a2c84a8534803b123c1c9805f040212b401982f502e6152c1c58ad912ba000400e827b04ee043411d8c5f071d00760198ad912ba000402f8393095a0bd42a5838b02e60d542a084450402070c00e838f0a5e0a3422e90db059900760198ad912ba000402f84ad05ea152c1c5817306aa150422282011fd6043400e83e280f301e427e80330636258a03cc48f09c212ac064807905f203fc5e540c9872613842ef80c9040224b45ce80650a6a0e3c0c2850b037e076a064c6890956073c1708e1903b501e603c80010cc6192406b820115de032421540d78a8224b403291b50a690326707838b1d824304086817307e61f82045c33704023e7c3438dd5058e0e7c1aa808b07260a2c8829191071d022e19b920b09f60e6203cc079091d01ce1de823f07fe17b43a08527096247041aa406f8666017c715806f01ae11fc19084ef09ee015c7258013002a044403984050ee614643ec90e680e70ccc715806f01ae11fc19084ef09ee392c02b8013022206c400f8e71023e01cc095860701ce03e404587bd0dae33946b58d39189e32a40b6818f00fa0b740ce814d0192126a045c08b0276085c1b482c9145904ee46e886f05923492045c08b042e22c2095c2df177e0b7c69b885b1a1101ce270812b05be34a46d28d511ad631840fe8072825721443f4813b106d047e03780d708fe13bc27b83331c560c8472580570026044402b8013036239c472583211c56047c09587e3106620f409dc2c906d104ae1048f6c823f392c190860701ce04ac0ad80711a5234c42328cfe822306c4738804f0ab203a41e083bb0786047c003811102b620d40cf81b7136a27041648d5c8223001c088883505be064a088c05f0276273c57b8aa3161a0444516413b827622c455689b900f6062c93685c68277427c16485ce823f06c402f84e1000e047c09d885710a220dc546884a827720d416f8d5f18a635dc6c5820303fa17ba08fc15b0fc620cc41e81e1059211946bb40d7895a13dc06b406f80de015a06bce4b0a9901be23f806e814f1ef468a8c7f1936335468d809107221252037c26b0a7a156c0748013035e46fa02fc11f217a029c11a886d023e01bc110830b0a6e260c25682cf00be04ec20d920d065a035c008801504ce0d94161826f03f2392c183413b814e01bc08f823510da0b3c03580570f8e0c1a037c0a7046a01bc09d8225155104ee185811e81b7242c49588f50bc6217a053c0a70ead0206167826b000e106404087a50e222ed40dd8644814f260c05385430a6e196a053c3bf046a029c28283f6814f08d4256813b2016168408f850300be1f1c0d983bf02d2029c0ae83071d62015c1e08035144a30cc06d878102de2c0c102812882df1e0c3a8819f0f95057691684db06fe38ac06c80050ab5047e02f8486823733a42ac8cf081b71ecc3b4874d082a1dfa053c11b1ba2029c06d40fd81c6096206dcdf90585035e02b830680bf017c23f80331c51017e23f84a480b733048fb8ae4806700cc06b854a806700cc4c1848f0066017c14b8292806712b406d805f03f201841aa8541006603f40008e97021a148407082fb00b503f6247859f041d00ce25680db00be07e406b8033077e0a4408f84d504da15d42e6850506520cb41fb81150b9201ac09f80d904fa040471581de80bf036c06b803300be0a4408f85cd091e12b408a850d01b213a40cb826d008200dc080405f81b6035c14580fd057230a429a854108860614295815d04fe0f5c02f82cb08be123c33080791baa13cc2b6415d8886147c0b9845f091e198403c8dd50c4e000207ec48f01b612b4286818506aa150400080fd021a1484070813d869212ba07ec48f01b600cc13e80fd00d62bc208ac24316cd03f6120819681b7036c0f381cf06aa09cc0198541091e05140a083f507de02b400080fd07c606ac1c540fd84fe069c1eb824b0119036e24780db000209cc01983ef02ba051206dc1cf01ae03f40e58033095a0f1c247886d098615041aa81c301b607ec030811506d903f607e8273006604f4247815d839e09bc0e5827301ae10941f7854900d621b41f38651083a0b3c194832d057504f67d0848e81fb03f42474115888a0bec82f8f8081fb073c06b816f10da145206dc1e9032e01040fb40d7895a036a019c28b095a00cc06b8293077e03f408a83510552) (ReplayFast.packedGroup 6 0x127c2ed80ef04de09d4702803508fe00e407e80d1064e0a1c01cc17300e62c0201ac82f006a0a1c1ea817300ce01cc0914035a2be030c0084005803a19cc1f88015001200141c28035008200ec0218a6f00720b9a002c67307e200fc0228a6f017200743398045007e29bc002803988fe08aa008c30f1a5e0f2c6614005803a0114339803f14de002401c801107e20fd406b837f042203842ad82bd090a176c0558169000903f613f800b0e921dec3c98a8b0f2902ae02f882f01c60a4c7238c330155038600e80090a7a155c08340438086010401d80d114de02e627b8342803b0074247407983522f3417680759b12333c1e58d8280d7056c2018ad4801319540048e2700d6121402f84a10a760ecc03a8f9d0ac201e427c82930422035c1a981871e0248b42f880fd17863e243408c33017102ae06680ab01161f52066c05f01870dcc05e80c30f061f040e68792818706345af40bd82e61d8c0e687608173017c15e8b0101160dcc5af818d0ec61d843b883b9010a41ea045c08b015705cc3b287630ec21de419a828d1a3d022e8ad85df04fe1d243bd81bf0f2901e61908323056d01d61978331056d01ae0048353076611fc7808f9d1786061c115868114de1d5a004c06b01860d4c8c3853b0766002425682691c4e0dfc28380dd076a0b8c1d54073a28e018c19a82c71eb100261a983b3090a0024039847a80130ecc24280bd01860d4c29d82e500ea0ea403c8009073a390a03cc06b090a0b9405e80c30ca101d61d9807381ba3dd2035c35303e9019e67c8cf3079632fa018cd7b17e20bac6c2401d894a007402f8488803b007401884d306a900c6018801d02c200a4033865500d6053c1a480aa80d7019c32a8541088a00c40b0810d022a12d407082fb23161482033c079008e019c145803102c2043413f91a90489019e033865500620584035834f03ee002a035c01d00ce19540188161021a0fcc014854100d609dc8b78519045e08ec0e3807506aa18cc0394075888a199403a406b803a19540188161021a00a42a081c3039e0d54222806b0cfe19dc32786b91bb20f6c11f88e30779019e0188161003a00a42a080670e1e09dc1aa81c3011602ae2a0844500620584086801d005201e413f81e9021e0f5a045c3550692084c046814f09a2074433c86891c320662033c03102c2077c00e803104760584086802900ce192c35b807506aa12ac07f918f05f212c47608213011a441416840758d6e192c6ec823f03560f5c882840e80cf01e411d854100ea0d54222827f00cd01d6315801d006200a42a08073030a3cdc092853480e712ac00681a280cf091444882d6806300741f980290a8200c4033827b1fd609e40e181cf00f208bc1aa844500d619ec33b86390d7201d432a816700e6050a03ac1c70cca0d3c11e844b0016474c2204073815a148413f834906de0f5a033c01d00ce0abc00e8167003a0fcc0a28143015a146c1498061003a00c401485410476116c13e835503861114035867b0cfe18e43189139168a104a035c4911f0206aa033c519003a09f41f98f7903d60252018c01d07e63ddc00e83f300d604ec0668001023e194200ec01d0222058404a803104f214640b68329000100c6018801d022205840fc828b0066072c0f5826f028e439c033816d023e04645ab406786aa0be446f85350a8e11f419480cd16ad00ce0b081e08063058c00ec01d0062019c0e7827b0066148a033c01d03f215041aa8067006601e42e2807305f60752039c07904f6070c7f5844503ee3b0c16b848b0119019e291803183f200742a0806706aa12d4018839705f60f340c184350cf6383c31586390a3a01ec6609139049201e2018c355096a150422283fd21fa01cc1ed8e0f08260d2401881c303b2396405c840e80630ff4270827b04fa0a2c117823b1ee214bc0184073a1fa13841a7852d00e61ad433c86950eba31e2033c01d1dea145c358401d81160afc0fc810d00ce022c00e807904ae15041cb80751c1e069c21a80ab0b1e1cc41aa87910a6901d61cb851d00f62e34230813d0d6a19841aa864723be01d2045c067021a07e42a0817d00f2064c1aa844506aa0ff4018852f0462022c87e84b523961cc435a83db0c92383c7af841281170ef417d8ea301160d242258e0f029d064e03c817d03f20ff4086819312c6463c17c84b11dd2193c13f86bb0ad214bc16b4193852605f60be81930c92195c0fc806707fa41ac291419382fa019c08681f91dd2064c17c8355095603fa0bec1f907fa019c086817d1c1e0f6c0398e5f1c2105f6033810d03f2150411d83fd08263d7c326864f0cee1aec293817d024a0d520bec3bd0356074479f856e80cf04340ed803303f215040fb842700ce0d5422281930c96193433b8f81038609dc03c85c50476148424182d680cf0ff4019817d12c6463c8c8853505f212c403390ff1dd1064e17d8ee915de45fc21a8e0f00f5045611f82130a4a064a041c1cf022a12ac27286150962084404189bc83f309140fbc27f00f107a6291827f096a09120f0c27d04e209ea0d4c1a91b19077e1a4852083b701e40eac27f07ad06ae1de84b5047d06a66c983cb19a100762a0818d003a14a2057c0af01ae0e0a0d3c49d04720fec11e419d87fe0d7a0c9c349179105be1e3836480030f94000416d87d200020aec3d90001)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac00e40a184fe2b8a047c469003901961e0801c80a304c4015c01d004e09ac05080b100ca02f401586570cb218dc30d8051003a0a341dd88ff003a14ec164836b04b60bc2028c915003a14ec164836b068a0eec02883aa8057007405e853b0056028421183f907fa023c1dd83a8817b00ac0588065017a002c1ff83470846195c31b836b0592245205ec02b0162019414688f907fe0d1c21186570c6e0dac16488fe8163037400e80270ab23682050c02701c6028406e80c9005602f4032841f016204dc2b2802701d6039c6e191d7105e0e8c15e80d0817b009c0758da081630ff409b40a181ba032401580272106039c05080b1004e03ac0718cf7025a3262058c7630ec214bc1468ffe814310041fc841f004e038c07580bd19da028405885671cce3712050c567003a0ffc1fe83f924ae371429d808f01420e92058c0b102be21c43f940b199c631ec66f8bd50162071206ec0dd0039032600e80c901bb1594013826b0525032600e80ad0056009c13580f701ba03bc0648065196a2e7c08188f3049e354c0bd82770a32144c22a411982c209ea081ccf7051a0a640af8d6d0ec20584088827b028a079c11240ed95e61fca064c02701ee3682015c01d004e05cc135801d0b2a420c0648129158a14bc0818763005611fc1628ab921960794076839882070074562852f050602143a380630996432c23f82c11605032600e8595158a0074145859521060a34015847f122a246c164839f00c61d5c00e8595078647041ef847081873c3c3448254805700741e18565122e030c015800a818700742ca810302d61d8c84181b312160b146a683871bd632242f88127198d0196046828d11ed00ae01585a68063032421b402b865e0cb46e28dc305261eba013c02700623612013c01d1b220c9c032800700560f04196832f1c96364c5f883951af6009c06181c51ac23fe411584f51cc222e4251831314a60b2453f40c39b2205640a880c2806300740158e4b1b220f0416d8e7d0061030e65680e519d5019600e802b1b220f0473985d708f239f4262402b8056164c68b802b00ca2fc40de82251ac1019600e8d9107760f0407480f51ce203ec6568c9319d6024416780c300e2019419483270562364a032cd7b18ae363418982330312497a015cd171b22074c0158d6100ca315c08c8bf101d203d407d8cad192633ac0a6829b207504660de811880cb00746c883c11ce22fc40de80c2805700746c883bb0056315c73881f1023217840038095045611fc0d784db00360192015c01d03a6345c6c883bb005608ac23f811b01d203d407d8e2b00ae32b46498ceb1af6004c00a80911d6e06bc173859b000e36141508480823700746c883bb078204642f08007035e006c8bc8064823300746c883c1018504567b6801c821f0eec00e409f8676027a086c01d000a00241c1838906ae0d6474382d30bee00fc001835c821300742ac811b0bb20bac6734107832a089c210822d1a1902ae002800903220aca017c01d020e0a0c48d83c1005e247c48a81dd02e60014084801d020e0a0c48d802f123e24540ee817306761fcc097890b058e3edc18e86210155042619d84290cae1d5c33182d916a6018a083c02f00be4382076caf900c500be004802f01da041c0b9810909621a642f683350d76242c32e819c82131d5c0b980cd021a018c0848699097a2c0a086c17307fe04245c78ffe82130cd409440ed805e12141f8805d877e1d5a017c01d08fe0074084853900120f04002805d22ae03b40868e870642113c017410d803a0f040028a8901de08da076c01d0a72455c1e08005087e03b475d80ef000637a202ec17307aa041c34c812921962be402e8062821300748b5826b07820d0c1ea8d90820f0a0c0054103803a3e6c1db853b0192023c09586ae81ff0a0c04640fd85be46da070cd13057a2f642d582ef0642345a049c09300f5035e1648616819b14ac296815a81870b3c0f68d7a817339c478840ab8c321a2417b81bd0c29029623f801c81170b2417b8f0f0c3101d602f848480e70a94455406d9b520f2c6694035806a0852035c33b1055019617384c4801b12ac03281cf0346463c81a827b0b920834006406782b626fc5638acb115220ea021c19f00d500ee4d1821d13b100e600e8539056a05bc22b4035979a0bac03a4011803a3c841a14005803a00242ed8011000a156c288803506fe48b47158106800b00741f8803900ce00441fa8557007600d45e18169000900ee00e847f0bb60fd41f880090a320ddc0e4803b003a0dd400480d707e2017c41783f500de03e421d83fb0f5636e41748dc28073007400885db07ea0fc4004802d00720ddc021406787e205cc1fa9092808700ec7588e4b179d00ee0b480a5020500461fa8756800b00d475d801d0bb6001401a803908fe1584932800901ae0fc402f882f06fe0af40fd82110aae13dc16982ab06fa09bc13a8c33019a022c00887c08073001401c801d032e155c0bc4039806a3aec5e7403587023c941c28fe7000a00d40368561017205d201acf251fce00d401c801d0ab614f40048e4b021100e600e8035070a155c1e94035803a3f9c7928005001200d429e855700ae042201ac01d070a00242ad80f301a200d422b81c8806b007400483850702156c07980d1065e0c9c0028fe70ac2499406b8f250a2e) (ReplayFast.packedGroup 6 0x9d42e4401d8686009c03481b3000d005600080650076011c08780f501f6121473882cf002a01ec08e8e4b00ae004c00f81b1000e02ec1648cab19ce3144689814d0d923aba00ac01d004e0cd402b801505ce0074013805f026e20bc1498031134e01046c482e91afd01a6034808900d60cec2ea8a748113208c543819f136101a619a83370d56208a033c343004e023c08588a6808f00040328046809b019400040478076013408a8067014201cc03a908500d2011c1a38b03130e2c02034c17300d2033484482c906e218d46ea863f24ae43a41ff80fd122d01a64c0895512f2067c29982df1e6a1e3c03440738efa01bc48080d711fd01be143827f0ef5019e026803b03660284028c007022a121402f80510efa139c164806700de05cc47c8bad121101be16480b3171a1e043bf87870c822e92033c90101661e12028c19f21ea09fc037404d807601340508051160204c41438fbf04fe08c43bd4051814a05cc841908905920dc431d86670eea0b247e3806306761d5c061892d21c1013601d80a5009a208c2608051016600dc3a74051904600dc0b9404d807602940268173219600de19d8036809b00ec0268051004e024c19d84dc80a3013427380010076043c04480ad045605a408083250646392c19080570266055400982930fa606b46ad8305036e001a026c0ad00760634028804d004e08ac0b48101064a0c8c725832104fe04cc68e80a7097605c2028c7ad01664322026c33b212500ee0928000806335bc1748d70805b0f4431140018252000401680311ec2014401d8d6300ce0b7c1a0804d0fd2207c038c21b1045019e0168129108200b40188f6100a2057c00e819500e6164a01dc0310642361a018c051005a164c0948001004e00b404e8e4b1a32057c01d8129019a063c5f08071051a00c42b6828104fe1ad4434886b01b6198c316403187f2100c018402d80a200b4242812900ce04a4000801d095a13e4198882c805b0144094809d004e00b41a08000813b04a404e408f866a0cdc5a4808f144e208c10b8d5c8077014409d803b019204ec2288007033e057c484827f1345026613f8a2680e706cc548406b80d600de1a18026800301440008067006e13bc19780271b0e02741748e2b1af9019e27b8027013a38ac02b8d7d002a0ba45d940378002019c04e802706422a5c075811b006e04ec0d982cf1176001404c8293108e203a033cd99027639c400e802709f212b41298ad31a32048419a84a900e500de84c90551699000609d80011b2e0cc41158d9906461bac41180371ab2019c1948d8f016e123458940678002365c11583311b320c8c375882300ce0ca4079827f172d03ce05b80379ed64264303803720f902de253850f01d5019e09d80011b2e08ac1988d9906461bac4178a39097a28fc46490cb039e00ca000c00102b604ec033817304fe288a033c3ff0077260413f8a3c800302dc000832f1b0d000605b80f3000e04ec1158d6301d6046c0008451033e00ea000c0eb023602dc09d84df0456358c07b800100ce05d404a406780160cac1fe828d00cd05d600584df02220212000c11b0a220fe41c883ff080632bc0b98e470002044484940f787f204ec2b084ab093203ac08388410a22100c14440f382be082a05bc0b711760326075811b036502de1fc815f027606d4115829306421bac54e8823016e2762055c2c91e1e0a6c7dd409d813a2d940c88d86813b35f41778bf2811f0b1419a807a80df0234059879480db35a40a982eb02e90146052802c80830fec0f1402f804e023c07980ef01ee00bc0a78ac1070e02aa017c027011e03cc07b8123005e02c460280411b5a0b3c1bc83d31a5a06e422a8d528083009c04780f301ee00bc05882bd01a2060c04e808f004e03dc15e806f005e02c402080c902fa01b2020c08d00a2009c07982bd01a2301402082fc80df009c04780f301ee00bc0588367180a0b3c068817d00da0324052847910e22d74037417d804e03cc16780d102fa060e4388479036505f602f802701e6301416780d1090a010602f822d08f20104037402f805e023c01380f702f902860508b5b0fe500be04780c1014200ba0bec2cf03da36b2078c05f08a100be060802f0e8d03260648485095a164a064c027011e03cc12980b103660322055c0d1065a10f2036c08f00da027601380f301a202ac23c80a5013901b6047806d004e02c405281b301e603c41128041019301bc602409d845621c2037c84d00dd01b6047802701e6048c16780d1090a11b404e847908e601b482780c9017e05f40288a59162905f616482c5061102fe05f808c81932ff43008d4c817f0b2416289e480db023c04e80bf012a04e40888327093e0f1432882e5105e01b40be80c900a20b24162833c82fb2964911404180822c9482b81ef209e194409c809480df009c0818d2c80db01b46d7401d80de0072040c0810039029e053801c82f7077400e415382a600720bcc25d003905d656f801c82db230400e4003800600720afcbb900390566359801c829f165400e41478f7a00720a1ce1f003904f612f801c82770eb400e412fa2ee0072096cd75003904ae794801c82533dd400e41279c0a0072092c3c30039048e2ab801c823f155400e411b8a7a0072081c559003903ae2ad801c81c70b5447f40dd882202f613f88128163)) (q (ReplayFast.packedGroup 6 0x12f425c84b1051a09342b28063010a103446484a9080e0bd47528e0b227e04440b988610596276a011c27f004e008c4c38285049a12f42b284b1104210343ef402380320a14013824d097a12e42b284b1068a008c0468009000a002c1c082bd200e00b401c83bf17c1008e00d8019050a009c22184bd09620d1c005802308ca031c330803d200d008e1a3800b0036006422182310a56008c063846b0cc219d42c88251051600c2011c34b069a012c0cf81a10592401c334861f0c7a0bc41798371010e008c02a84530b2d00f60048b7c807328fc2068892806b0b24221853080630a8c4f4918f110500b6330866b0fa217ec0bf80ae804f0a1425e84b104fe09342b28a2f081a2232000c0e70001007607c80008037048c000401982060002001c00101de000400d8e87020600640028383000629c200dc0010206006400280ef071100660008027020603e400c82cf01a211e4052801b17fe353c018801d037635a2013c001020603e40528027005a0bbc1158be8805b0004052802702060064012c22b1ad9006605283430002006419180ef02562a2475d8024803302941a181670031009e0f680bf043a088c54082c5154d00660008103014a0c8407c8e6d059e01b41a1843302f60c8c1d780b105262a0c8428019058a0b244d64019874e00646d285eb1b65000e01f8002804b000c6f4401d859e208c0f68ad0803711cc192800680330a5400540178162000200ac065000a08da009c013100a1f6a009c21700e1001e000810301a1000602b8015000e0a440008007002a046c093832f0026005c26280e9027a044c0544017800e05ec00e4013800e049c00a847516d1001e00081250032028400c81690026000400b8065014a006c5e9800708f2042473e8cd5045606f4670401b802602941a180250036004c000801700ca00640528027005a11cc5fb803515222f9c73e84e317d61eb41648afa806b004c018c0a5045500b600080170081009600b8013014a006c003c00100ca001c0dd822b152239f46ae82ef05d6009c1908d5e8037004c00b8479014a0d0c02080008033005400980a50002006400d8343004a0c64024839a804b000406f8013002e131423c8015232a004a00cc00100ca0b3c0098017014a0d0c26284790031006e00a8001002e043c0328013014a0404069801b0146015c1a184c5007204da00dc015002e004c0008065014a046c1678343098a11e413040178026029400a811b0002005c03280e901f639c411580b9059e006c012846f005a09cc089842e805b07cc03340258026000407491950029005e580801706660134027808b2109005e00b800101d2004c00a84752329005e0098027014a006c115868d002d006e00a811b00022c9408b40179ce201fc00980a51046009c00080fb01ea03a400b8015049a34146458ce1189a32941e88eb8802f004c05288231ce2000407d80f501d2019400a811b003600b40db81f3000e11bc0d28017012e0f74266401b802a093463f8c9b1a3a3354048814d0406124a009c001021e004a00bc3d50062069407f80c5016609cc6464013802a000401e8035090a13dc27783210026019408d831f059e03840128a9106063dac0d780a9061a005c00d816f0086011c5f68bef02a61234347814b1e85011e17581bd1abd010e5f581bd1ab90096000803d0026019401a8485059e038419184f709de0c8419981ed08a220fc5f58d7f1aba35dc6c084bf004a0b7c200883a806b005408d8035000200f4020c041098900f60008015023603a411d8e5304c900d611d81c88033005408d800101ca46fa009c00100ca2c9482b8485006a05bc0098195077e05740bb40138002019482b8b25006a05bc00a811b022e39f417384c50032039406f848509ee13bc0ca8013077e06bc09b815d01022c0a01ac001002a2c9408d811700ca39f417384c5090a13dc0ca8157007a046c11d86850991006600a8105025a00547398544802b011c0528015000206cc07480e501be0494032801900d200d4021813700a1010e1678bb4806b01a402380a5002a000408781b3000e391c07280df01d20494032801900be20bc01a814100a23254021807280d3028403480150002039406f813680d30004087804700be049441780151c8e039406f80e900ca029400c8141006b00d403484c4806b0c7c167803480330e8400c4069813601e2023c001021e121400a804701b1015e0208000808f011c00a8e4700ed011e023801501b200040328deb024a0a4c0b681d6808f0054074800080770cec19a89ea80330b9c00c80d8806f04441df4031a0ce0d0c04f8026804302ac214401d80be0d0a00ac01d002a029401d81730686009c04c833714d1007600e8015007602941a18027003f09fc1ea401d80020074032808c803b0054052803b003a007c0358822803f0004087800b014a00dc51882c9031a189200ec015014a00ec01b891a802b0054023803b003a007c2c9811d03a612b42e283bf059e07b45f58031027e0084628403197d604740108101079e314200fc03b008e005400e801f032a2c941df8111208a00c4190831f064600d409a8139020100c600080310989007e000801f00830194167401f8076011c00a801d03662a4427b8001023e001c2628225077e007c018c10f05cd007e088832d064e0ad407081b9179a) (ReplayFast.packedGroup 6 0x98a009c00900460f82008c00900560054164801102f600840b94011802600bc0088019020d00ae01780111191004e01780111192002400a802f002208b4009801900560b243ab8a7d1ad100ae0028009002a00bc008801305021d5c42f803311de00b401d8343005500ce79c8fa9054500b600a802f00320b2400180090022004c20f843f08720ccc1fc8599242a05e442d4015800a45c4008c005005a00bc01c8941219624bc165801500c612ac0b184d302e60ff4019803f12fa00ec008802a807f14ac45f9006806712c400091c112f900560028941125e0b2c7e386690c6200cc861800300760c749048061002900ee00c800306660bfc1ea4033800a250449782cb0aca444c4bd81c3006500e600283b1005a002401d8063010a134c01c8172807712d47e38fa91c3100e6004821d005e00e43318689019500e67e384d908c100b600283b1000a00bc00c802d02f60b3c1ea83431b5900b6017802d000a0064167822b1ad100be002805f014a00bc4c0894500720a8c4994039800a017c0178039128a0b24334863d1cc600dc870403980be00bc0528017062d00be00b8005005e001c00480a50072441435a86b70cc618dc32f8573127a0b247e38063000a24f40048e630506058c3b84039800a240447b844305922b1422c80370cd218f4731402f800a001c05283b1088e0cfc4774009922a00bc3f9800910ba1d540ca80a5123608b410c8146805f245c0178075123d00be0028038803f0ff48eb4009800a02343f9800900be246c48a805f02f605cc164848506763c3c231892d0116186432b868900c6014c17884ed08521394275914f02a2080c1534009803e247c017803b014a245c00c801711e605ac00484f1041634e201dc005122a023416489151236007c01d86892492242a01dc6630c6e116427f800506d60232017c005122a007c48f808d00c60b247e386630d1200bc82d891a805f018c05289171eb6001448a87f3011a0b247e386610ca61114907802e803f247c01d8917002e029400f891a8077001448a80398fe60234000801711e615cc33786630546242a017c01711e5007e002800d005a0874479852f043221740468211003e0b240018023005e11847e3818514f500be00c86610cc63754344856909ca0fe4199833b087a05ca016c4b713150036411800d005a11443ff80050fee00bc16587f4805f00140bd81730fee1fcc010cf0f0cae0cec010402d800a00343fb87ff104600bc3ed802d05921fcc00b87f101da14bc0f2806309a62d6a016c00d02e61ffc411800d005e1f6c01c803b005a23c43fa403b85361fca01cc0050fee1fd44818614805f003414087f2801b005c13f8823001a05ec01785930072207405e800510360234165819b1e1e1a2201cc17b103600e419c8812807312c409983f902f6206c00281d3011a1b7c21182030cb2087c30d82f7058a204a006c27f0b260014228880b0a5e0234411802f030a2074143800d0072208c22884b1096a103441040398ad6037435a400d800a1d24046828b001a208440984b516d60b2c4568118805f00ec13f87ff000a1fdc01c802f08a200ec146882323e2200416484610cc23754224859280771fcc1438005005e114441180390b26074c0468813103a0b2c2088a9f0d1219ac2fd9115066e02d42728fb7242a12ec34b402f904600ec01f8749000a05ec40d87f310260ce40468593103a104401e8689005d00fe2d1803b82f62b7405080050b26208c13f87f70fea0ce401d80630ffe00f61658fb702b201840888161025d00ee19c892d010620043448f310ffd00e601880170fe100c600b827f101500be0418820805b00044008023896212d40b2401f8ffe087448a401582c204440a24005802a007c4368019000a017200fc019000a00541df8b50802b121400180150032005c242810d015a0d0c011802f003e00ea011c019002e121408680c12121007601d89e3066e289a003c0a500020dec0008acf0046001c00084b1003a159458183bf081a0bd47528111005a0a3413f8063125605cc06a893c805b245c51b89e7144602340c683fd00b5008e00088ee803b12b44774007800e0004052801c800f12c47eb84b5000e000400ec99b04fe2402003c00700c647042234007888e1594206827f1339000625e8023002e118c0188463090a00640008005080d0006011801700022d8c4054001802e1594258802d0962118c00b8001003a12142548059009e006440184f7059e001a016c40d0329007623184b1097a008c00b856500621214193801c800312c423184bd0046005c00084c7005a00c60c08f8e805b0c9c2b2801d8952127c28b8a2b0061000600e8001002e008c25e8565096200e4408401d8002005c01184bd003a00b201cc40d031d007600080170046159400e818e8003000423184bd0046005c72590550aca00e44e8803f1d0e00f201fc9d108c641540cb8045007b230c16389ae8073065400ec4b10819000601184bf00322f7414f801d000239c401c82df19b63284622807d019d00e66418cd9193e310c048807d029a124a018c4a90642089427c402d96822742013c017133d008e0138023097a018c2588009922a093423185650fe605ac004840d10b90026126846303a607043a9818b032a0b7c175800b0032002467f8d2522f206c2013c2810046))) (q (q (ReplayFast.packedGroup 4 0x2c16482cf001b0074006400b800a002c51a817b00be2884518833b068602fc1678142801700045168007002e266429780a5000a27945188285050e02fc1678337111a1e4c005800d8686050a005c17b0256053c2698029146a0fe41998a2f119e28c2000c00d0002002c0088463000a0234242805f006e28d40148a2113ca02fc19a801e80230004580400d84fe001a005ce0b000300140038131002e001c000806f001a035c00580010886001c263827f048e111c86789a3006e199c29583490be50036003800b031a00040bd805f002e433c331868904fe01bc223800d132e009c19c803d01062672006c017000e09fc4c7400b800e00c4000c007001a0b2423184850022008400085330462110c33786b508ce441416d800b0bba006c00c83451dfe0e92008c05f08a2261c1a4917b006e4312006c007046200d2004c0a50019001e00980110012005c00687f1014a1ffc0038801002a28ec88240218cc6401a00ac0050761004e00880f100190046008801512e2000c00c8013004210fc1f98b008043004c0088021001225d410e801902e60cec012401380420d0c008817b12f200240108975043a00544b8801711fe0a0400988688043005400880a512e1005600484630022121402f89790002005c47f80e3051a44142e086b70a02) (ReplayFast.packedGroup 3 0x18c419b831505f23edc030824b015a0a1c5c686890006139425887b5002a15840a48797178a05c200ac005001a002c000808d00220b240038009031a11843348631066e0c5417c8b8d0d12139425887b5049602b4143863d0006025400a8bc5241204443ce4015800a02343cb80139cc604da006ce8d00030004003800d002628e400c8003050e1e641f982368027000400380a5002600a480b40138002001c1438794801b0014167800b011a0b24000800d0026005419a80a513cd005600080a51445004e00282cf001602341648001000e02940a1881f13ce0634007828723ea065401b87948023001402f808d02f6)) (q (ReplayFast.packedGroup 2 0x9fc002800b011a001c00084e105920b3c0068009031a000c11681951a0e08644418337001e348a001c005001602341648007001a00240c684610cd218f400180110026458423b4013800a001c04682c9031a0a1c3c484610cd218f40568012802300140058001011a00441648007001a00240c684610cd2) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27044 : (runProg 6 (evenMask 217) (s27044,get4 s27044 0) p27044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h103 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5083 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1137 7),(R Z5616 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2411,Z6860,Z2411,Z2411⟩,Z3575⟩,⟨⟨(R u7 Z338 7),Z5221,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5740 u102 102) u114 114),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),Z7087,(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩,Z3823⟩,⟨⟨(R u76 Z593 76),(R Z5322 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1894 u39 39),Z5846,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u57 Z2946 57),Z7501,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4429 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5411 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2183,(R Z6310 u28 28),Z2183,Z2183⟩,⟨Z3319,(R Z7747 u28 28),Z3319,Z3319⟩,Z4959⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5123 u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1205,(R (R Z5632 u96 96) u114 114),Z1205,Z1205⟩,⟨Z2463,(R Z6897 u44 44),Z2463,Z2463⟩,Z3661⟩,⟨⟨(R u65 Z424 65),(R (R Z5262 u102 102) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u125 125),(R Z7211 u44 44),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3859⟩,⟨⟨Z654,(R (R Z5363 u90 90) u102 102),Z654,Z654⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5974,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z3018,(R Z7535 u44 44),Z3018,Z3018⟩,(R Z4539 u102 102)⟩,⟨⟨Z932,(R Z5441 u96 96),Z932,Z932⟩,⟨Z2224,Z6466,Z2224,Z2224⟩,⟨Z3376,(R Z7787 u44 44),Z3376,Z3376⟩,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5162 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5648 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩,Z3718⟩,⟨⟨(R u76 Z479 76),Z5282,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1718,Z5795,Z1718,Z1718⟩,⟨Z2847,(R Z7303 u44 44),Z2847,Z2847⟩,(R Z4079 u102 102)⟩,⟨⟨(R Z699 u94 94),(R Z5379 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u103 Z2064 103),Z6050,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z3056 121),(R Z7591 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4711⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5475 u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u76 Z2284 76),Z6634,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3430,(R Z7837 u44 44),Z3430,Z3430⟩,(R Z5036 u114 114)⟩⟩,⟨⟨⟨Z247,(R Z5198 u90 90),Z247,Z247⟩,⟨Z1389,(R Z5722 u102 102),Z1389,Z1389⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7018 u44 44),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u76 Z577 76),(R Z5300 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1791 u39 39),Z5819,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2878,(R Z7434 u28 28),Z2878,Z2878⟩,(R Z4275 u90 90)⟩,⟨⟨Z778,(R Z5395 u90 90),Z778,Z778⟩,⟨(R u121 Z2126 121),(R Z6154 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z7692 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4937 u90 90)⟩,⟨⟨Z1088,(R (R Z5600 u96 96) u102 102),Z1088,Z1088⟩,⟨Z2339,Z6810,Z2339,Z2339⟩,Z3510,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5087 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),(R Z5620 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2428,Z6885,Z2428,Z2428⟩,Z3615⟩,⟨⟨(R u7 Z342 7),(R Z5239 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5745 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),Z7102,(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116)⟩,Z3827⟩,⟨⟨(R u76 Z597 76),(R Z5326 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u103 Z1911 103),Z5851,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u121 Z2951 121),Z7515,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4443 u96 96)⟩,⟨⟨Z875,(R Z5415 u90 90),Z875,Z875⟩,⟨Z2188,(R Z6362 u28 28),Z2188,Z2188⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩,(R (R Z4980 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5138 u84 84) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5636 u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6922 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3671⟩,⟨⟨(R u65 Z431 65),(R Z5266 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5777 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2800 126),(R Z7244 u44 44),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3863⟩,⟨⟨(R u30 Z660 30),(R (R (R Z5367 u90 90) u102 102) u114 114),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5990 u28 28),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z3022 57),(R Z7548 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4587⟩,⟨⟨Z943,(R Z5456 u102 102),Z943,Z943⟩,⟨Z2238,(R Z6538 u28 28),Z2238,Z2238⟩,⟨Z3385,Z7803,Z3385,Z3385⟩,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5172 u84 84) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1305 30),(R Z5652 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2518 57),(R Z6972 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨Z509,Z5288,Z509,Z509⟩,⟨(R u36 Z1726 36),Z5800,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2851 u39 39),Z7337,(R Z2851 u39 39),(R Z2851 u39 39)⟩,(R (R Z4147 u84 84) u102 102)⟩,⟨⟨(R Z704 u94 94),(R Z5383 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u57 Z2089 57),Z6082,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),(R Z7596 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R Z1049 u29 29),Z5486,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2306,Z6678,Z2306,Z2306⟩,Z3446,Z5041⟩⟩,⟨⟨⟨Z270,(R (R Z5202 u90 90) u114 114),Z270,Z270⟩,⟨Z1393,(R (R Z5726 u102 102) u114 114),Z1393,Z1393⟩,⟨(R Z2635 u52 52),Z7026,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3782⟩,⟨⟨(R u76 Z581 76),Z5304,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u36 Z1819 36),(R Z5823 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7446 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5399 u90 90),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7708 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4943 u90 90)⟩,⟨⟨Z1108,(R (R Z5604 u96 96) u102 102),Z1108,Z1108⟩,⟨(R Z2346 u125 125),(R Z6835 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3521,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5098 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R Z5624 u96 96),Z1182,Z1182⟩,⟨Z2433,Z6889,Z2433,Z2433⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R Z5243 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1592 93),(R Z5751 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3831⟩,⟨⟨Z621,(R (R Z5344 u90 90) u96 96),Z621,Z621⟩,⟨Z1931,Z5865,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7522 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4453 u96 96)⟩,⟨⟨Z883,(R Z5433 u96 96),Z883,Z883⟩,⟨Z2207,(R Z6386 u44 44),Z2207,Z2207⟩,⟨Z3339,(R (R Z7759 u28 28) u44 44),Z3339,Z3339⟩,(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5146 u84 84) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1239 57),(R (R Z5640 u96 96) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2493,Z6927,Z2493,Z2493⟩,Z3677⟩,⟨⟨Z458,Z5272,Z458,Z458⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,(R Z7256 u28 28),Z2825,Z2825⟩,Z3880⟩,⟨⟨(R u30 Z669 30),(R (R Z5371 u90 90) u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6006,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z3032 57),(R Z7563 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4627 u114 114)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5461 u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2269,Z6582,Z2269,Z2269⟩,⟨Z3413,Z7811,Z3413,Z3413⟩,Z5021⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z5178 u84 84) u114 114),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1363 u28 28),(R Z5712 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2548 121),(R Z6993 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨Z519,(R Z5292 u114 114),Z519,Z519⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5806 u114 114),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2856,(R Z7357 u28 28),Z2856,Z2856⟩,(R Z4211 u102 102)⟩,⟨⟨(R u7 Z714 7),(R Z5387 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z2102 57),Z6118,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7614 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5495 u114 114),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6769 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3470,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5206 u90 90),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u93 Z1485 93),(R Z5731 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 Z2644 116),Z7063,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3787⟩,⟨⟨(R u76 Z585 76),Z5311,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5834,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u116 Z2911 116),(R Z7470 u44 44),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5403 u90 90) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6214,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3256,(R Z7734 u28 28),Z3256,Z3256⟩,(R Z4947 u90 90)⟩,⟨⟨Z1118,(R Z5608 u96 96),Z1118,Z1118⟩,⟨(R u126 Z2386 126),(R Z6843 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3547,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5119 u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1195,(R Z5628 u96 96),Z1195,Z1195⟩,⟨(R u103 Z2441 103),Z6893,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3653⟩,⟨⟨(R u65 Z415 65),(R Z5258 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,Z5759,Z1614,Z1614⟩,⟨Z2748,(R Z7163 u44 44),Z2748,Z2748⟩,Z3839⟩,⟨⟨(R u93 Z635 93),(R (R Z5348 u90 90) u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5958,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R (R Z7527 u28 28) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4467 u96 96)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5437 u96 96) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2217,Z6430,Z2217,Z2217⟩,⟨Z3353,(R (R Z7765 u28 28) u44 44),Z3353,Z3353⟩,(R Z4988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5155 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1256 u29 29),(R Z5644 u96 96),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2503 u128 128),Z6939,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3710⟩,⟨⟨(R Z462 u12 12),Z5277,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1704 65),Z5791,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2830,Z7299,Z2830,Z2830⟩,Z3884⟩,⟨⟨Z685,(R Z5375 u90 90),Z685,Z685⟩,⟨Z2044,Z6026,Z2044,Z2044⟩,⟨(R u121 Z3046 121),(R Z7584 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4659⟩,⟨⟨Z973,Z5468,Z973,Z973⟩,⟨(R u76 Z2275 76),Z6606,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3424,(R Z7827 u44 44),Z3424,Z3424⟩,Z5029⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5191 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R Z5716 u102 102),Z1375,Z1375⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6997 u28 28) u44 44),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3760⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5296,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z5815,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u103 Z2863 103),Z7404,(R u103 Z2863 103),(R u103 Z2863 103)⟩,(R (R Z4261 u90 90) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z5391 u90 90) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 Z2119 121),Z6138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3117 116),(R (R Z7648 u28 28) u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4927⟩,⟨⟨(R u30 Z1081 30),Z5507,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2328,(R Z6796 u28 28),Z2328,Z2328⟩,Z3501,Z5053⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5212,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5736 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u116 Z2649 116),Z7075,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3803⟩,⟨⟨(R u76 Z589 76),(R Z5318 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1871,(R Z5839 u114 114),Z1871,Z1871⟩,⟨(R Z2928 u128 128),Z7480,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4331⟩,⟨⟨(R u65 Z847 65),(R (R Z5407 u90 90) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2171,(R Z6254 u28 28),Z2171,Z2171⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7742 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4951 u90 90)⟩,⟨⟨(R Z1127 u94 94),(R Z5612 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2401,(R Z6852 u44 44),Z2401,Z2401⟩,Z3569,(R (R Z5079 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5084 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R Z5617 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2413,(R Z6865 u44 44),Z2413,Z2413⟩,Z3579⟩,⟨⟨(R u7 Z339 7),(R (R Z5236 u96 96) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5741 u102 102) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),Z7088,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,Z3824⟩,⟨⟨(R u76 Z594 76),(R Z5323 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1895 u39 39),Z5848,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u57 Z2947 57),(R Z7502 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4431 u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z5412 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2185,Z6314,Z2185,Z2185⟩,⟨Z3321,(R Z7748 u28 28),Z3321,Z3321⟩,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5124 u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1207,(R Z5633 u96 96),Z1207,Z1207⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6898,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R u65 Z427 65),(R Z5263 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),(R Z5774 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u125 125),(R Z7217 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3860⟩,⟨⟨(R u30 Z655 30),(R (R Z5364 u90 90) u102 102),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5978,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u57 Z3019 57),Z7541,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4543 u102 102)⟩,⟨⟨Z938,(R Z5442 u96 96),Z938,Z938⟩,⟨Z2233,Z6474,Z2233,Z2233⟩,⟨Z3380,(R Z7791 u44 44),Z3380,Z3380⟩,(R (R Z5006 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5163 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5649 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2509 57),Z6952,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨(R u76 Z481 76),Z5283,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1720,(R Z5796 u114 114),Z1720,Z1720⟩,⟨(R Z2848 u39 39),(R Z7316 u44 44),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4083⟩,⟨⟨(R Z701 u94 94),(R Z5380 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6062 u28 28),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u121 Z3057 121),(R Z7592 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4727⟩,⟨⟨Z1023,Z5479,Z1023,Z1023⟩,⟨(R u76 Z2287 76),(R Z6638 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3441,(R Z7843 u44 44),Z3441,Z3441⟩,Z5037⟩⟩,⟨⟨⟨Z267,(R Z5199 u90 90),Z267,Z267⟩,⟨Z1390,(R Z5723 u102 102),Z1390,Z1390⟩,⟨Z2613,Z7022,Z2613,Z2613⟩,Z3776⟩,⟨⟨(R u76 Z578 76),(R Z5301 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u103 Z1802 103),Z5820,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2888,Z7439,Z2888,Z2888⟩,(R Z4279 u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z5396 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z2128 121),Z6166,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7693 u28 28) u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R u30 Z1093 30),(R (R Z5601 u96 96) u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2342 u125 125),(R Z6814 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3515,(R Z5064 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5089 u84 84) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),(R Z5621 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u103 Z2429 103),Z6886,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3618⟩,⟨⟨(R u7 Z343 7),(R Z5240 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,(R Z5748 u102 102),Z1553,Z1553⟩,⟨Z2719,(R Z7118 u28 28),Z2719,Z2719⟩,Z3828⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1922 u69 69) u102 102),Z5852,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u121 Z2952 121),Z7516,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4445 u96 96) u114 114)⟩,⟨⟨Z877,(R Z5416 u90 90),Z877,Z877⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨Z3328,(R Z7753 u28 28),Z3328,Z3328⟩,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5141 u84 84) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5637 u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2482,Z6924,Z2482,Z2482⟩,Z3672⟩,⟨⟨Z436,(R Z5267 u102 102),Z436,Z436⟩,⟨(R u65 Z1692 65),(R Z5778 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2807 126),(R Z7249 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩,⟨⟨Z663,(R (R Z5368 u90 90) u102 102),Z663,Z663⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5994,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z3029 57),(R Z7553 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4607⟩,⟨⟨Z958,(R Z5457 u102 102),Z958,Z958⟩,⟨Z2239,(R Z6542 u28 28),Z2239,Z2239⟩,⟨Z3386,(R Z7804 u44 44),Z3386,Z3386⟩,(R Z5011 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5709 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2525 57),Z6976,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3737⟩,⟨⟨(R Z514 u12 12),Z5289,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1729,Z5801,Z1729,Z1729⟩,⟨Z2852,Z7347,Z2852,Z2852⟩,(R Z4189 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z5384 u90 90) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2091 57),(R Z6086 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z7597,Z3071,Z3071⟩,(R Z4911 u84 84)⟩,⟨⟨(R u93 Z1054 93),(R Z5488 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2310,Z6686,Z2310,Z2310⟩,Z3447,(R Z5042 u114 114)⟩⟩,⟨⟨⟨Z290,(R Z5203 u90 90),Z290,Z290⟩,⟨(R u76 Z1430 76),(R Z5727 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2637 u52 52),(R Z7058 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3783⟩,⟨⟨(R u76 Z582 76),Z5306,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u36 Z1822 36),(R Z5824 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7448 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4297 u90 90)⟩,⟨⟨Z811,(R Z5400 u90 90),Z811,Z811⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6194 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7714 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4944 u90 90)⟩,⟨⟨Z1112,(R (R Z5605 u96 96) u102 102),Z1112,Z1112⟩,⟨(R u126 Z2377 126),(R Z6840 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524,(R Z5070 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5116 u84 84) u96 96) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,(R Z5625 u96 96),Z1184,Z1184⟩,⟨(R u103 Z2435 103),Z6890,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3647⟩,⟨⟨(R u1 Z392 1),(R Z5244 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5752 u102 102),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7132 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R Z625 u29 29),(R (R Z5345 u90 90) u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1937,Z5870,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z7523 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4455 u96 96)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5434 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2209,Z6402,Z2209,Z2209⟩,⟨Z3341,(R Z7760 u28 28),Z3341,Z3341⟩,(R (R Z4985 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5148 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1244 57),(R (R Z5641 u96 96) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2495,(R Z6928 u44 44),Z2495,Z2495⟩,Z3696⟩,⟨⟨Z459,Z5273,Z459,Z459⟩,⟨(R u65 Z1700 65),Z5788,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,(R Z7268 u44 44),Z2826,Z2826⟩,Z3881⟩,⟨⟨Z680,(R (R Z5372 u90 90) u102 102),Z680,Z680⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4635⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5462 u102 102),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2271,(R Z6586 u44 44),Z2271,Z2271⟩,⟨Z3415,(R Z7812 u44 44),Z3415,Z3415⟩,(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5181 u84 84) u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1365 u28 28),(R Z5713 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2550 121),(R Z6994 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3757⟩,⟨⟨(R u76 Z522 76),Z5293,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5812,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u103 Z2857 103),Z7372,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4215⟩,⟨⟨(R u7 Z716 7),(R Z5388 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2112 121),Z6122,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7623 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4920 u84 84)⟩,⟨⟨Z1076,(R Z5498 u114 114),Z1076,Z1076⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3471,(R Z5046 u114 114)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5207 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u93 Z1487 93),(R (R Z5732 u102 102) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 Z2645 116),(R Z7064 u44 44),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3789⟩,⟨⟨(R u76 Z586 76),(R (R Z5314 u90 90) u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5836,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u116 Z2916 116),Z7474,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5404 u90 90) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2164,(R Z6218 u44 44),Z2164,Z2164⟩,⟨Z3257,(R (R Z7737 u28 28) u44 44),Z3257,Z3257⟩,(R Z4948 u90 90)⟩,⟨⟨(R Z1123 u94 94),(R Z5609 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 Z2390 126),(R (R Z6844 u28 28) u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3560,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5120 u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1197,(R Z5629 u96 96),Z1197,Z1197⟩,⟨(R u103 Z2444 103),Z6894,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3654⟩,⟨⟨(R u65 Z418 65),(R Z5259 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1620 30),Z5764,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2755,(R Z7205 u28 28),Z2755,Z2755⟩,Z3840⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5349 u90 90) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5962,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7528 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4523 u102 102)⟩,⟨⟨Z919,(R Z5438 u96 96),Z919,Z919⟩,⟨Z2220,(R Z6434 u44 44),Z2220,Z2220⟩,⟨Z3372,(R Z7767 u28 28),Z3372,Z3372⟩,(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5158 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5645 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2504 u128 128),Z6940,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3712⟩,⟨⟨(R u76 Z467 76),Z5278,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1706,Z5792,Z1706,Z1706⟩,⟨Z2834,Z7300,Z2834,Z2834⟩,Z3885⟩,⟨⟨Z687,(R (R Z5376 u90 90) u114 114),Z687,Z687⟩,⟨(R u36 Z2047 36),Z6030,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3047 121),(R Z7588 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4663⟩,⟨⟨Z976,Z5471,Z976,Z976⟩,⟨(R u76 Z2278 76),Z6610,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3425,Z7831,Z3425,Z3425⟩,Z5031⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5193 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1376,(R Z5717 u102 102),Z1376,Z1376⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7000 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3761⟩,⟨⟨(R u76 Z573 76),Z5297,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u103 Z2865 103),(R Z7407 u44 44),(R u103 Z2865 103),(R u103 Z2865 103)⟩,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z5392 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 Z2121 121),Z6142,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3120 u128 128),(R Z7688 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4931 u114 114)⟩,⟨⟨Z1082,Z5508,Z1082,Z1082⟩,⟨Z2330,Z6798,Z2330,Z2330⟩,Z3503,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5214,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5737 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2658,Z7077,Z2658,Z2658⟩,Z3805⟩,⟨⟨(R u76 Z590 76),(R Z5319 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1879,(R Z5840 u114 114),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4343⟩,⟨⟨(R u65 Z849 65),(R Z5408 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2173,(R Z6278 u44 44),Z2173,Z2173⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7743 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4953 u96 96)⟩,⟨⟨(R Z1128 u94 94),(R Z5613 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2402,Z6856,Z2402,Z2402⟩,Z3570,(R (R Z5080 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5085 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),(R Z5618 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2417,(R Z6874 u44 44),Z2417,Z2417⟩,Z3611⟩,⟨⟨(R u7 Z340 7),(R Z5237 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5742 u102 102) u114 114),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R Z7091 u44 44),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116)⟩,Z3825⟩,⟨⟨(R u76 Z595 76),(R Z5324 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1897 u39 39),Z5849,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7512 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4435 u96 96)⟩,⟨⟨Z864,(R Z5413 u90 90),Z864,Z864⟩,⟨Z2186,Z6330,Z2186,Z2186⟩,⟨Z3323,(R Z7749 u28 28),Z3323,Z3323⟩,Z4961⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5125 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z5634 u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6900,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3668⟩,⟨⟨(R u65 Z428 65),(R Z5264 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R Z5775 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u125 125),(R Z7238 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3861⟩,⟨⟨Z657,(R (R Z5365 u90 90) u102 102),Z657,Z657⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5982,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z3020 57),(R Z7542 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4551 u102 102)⟩,⟨⟨Z940,(R Z5454 u102 102),Z940,Z940⟩,⟨Z2236,(R Z6478 u44 44),Z2236,Z2236⟩,⟨Z3382,(R Z7799 u44 44),Z3382,Z3382⟩,(R Z5008 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5169 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1293 30),(R Z5650 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u57 Z2512 57),(R Z6955 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨(R Z491 u90 90),(R Z5286 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u36 Z1723 36),Z5798,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2849 u39 39),(R Z7322 u28 28),(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z702 u94 94),(R Z5381 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R (R Z7593 u28 28) u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4904 u84 84)⟩,⟨⟨(R Z1044 u29 29),Z5480,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2289 u100 100),Z6654,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3443,(R Z7845 u44 44),Z3443,Z3443⟩,Z5039⟩⟩,⟨⟨⟨Z268,(R Z5200 u90 90),Z268,Z268⟩,⟨Z1391,(R Z5724 u102 102),Z1391,Z1391⟩,⟨Z2632,(R Z7023 u44 44),Z2632,Z2632⟩,Z3778⟩,⟨⟨(R u76 Z579 76),(R Z5302 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1805,Z5821,Z1805,Z1805⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7440 u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4283 u90 90)⟩,⟨⟨(R Z780 u12 12),(R (R Z5397 u90 90) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2131,Z6174,Z2131,Z2131⟩,⟨Z3211,(R Z7696 u28 28),Z3211,Z3211⟩,(R (R Z4941 u90 90) u102 102)⟩,⟨⟨Z1103,(R (R (R Z5602 u96 96) u102 102) u114 114),Z1103,Z1103⟩,⟨(R Z2344 u125 125),(R Z6819 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3517,(R Z5065 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5096 u84 84) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),(R Z5622 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2430,Z6887,Z2430,Z2430⟩,Z3620⟩,⟨⟨(R u7 Z344 7),(R (R Z5241 u96 96) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1560,(R Z5749 u102 102),Z1560,Z1560⟩,⟨Z2735,(R Z7128 u28 28),Z2735,Z2735⟩,Z3829⟩,⟨⟨Z599,(R (R Z5342 u90 90) u96 96),Z599,Z599⟩,⟨Z1925,(R Z5856 u114 114),Z1925,Z1925⟩,⟨(R u121 Z2953 121),(R Z7518 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4447 u96 96) u114 114)⟩,⟨⟨Z879,(R Z5417 u90 90),Z879,Z879⟩,⟨Z2200,Z6374,Z2200,Z2200⟩,⟨Z3335,(R Z7754 u28 28),Z3335,Z3335⟩,(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5638 u96 96) u114 114),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2484,Z6925,Z2484,Z2484⟩,Z3674⟩,⟨⟨Z440,Z5268,Z440,Z440⟩,⟨(R u65 Z1694 65),Z5782,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),(R Z7252 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3868⟩,⟨⟨(R u30 Z664 30),(R (R Z5369 u90 90) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5998,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z3030 57),(R Z7557 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4619⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5458 u102 102) u114 114),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2240,(R Z6550 u28 28),Z2240,Z2240⟩,⟨Z3388,(R Z7808 u44 44),Z3388,Z3388⟩,Z5018⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5175 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,(R Z5710 u102 102),Z1341,Z1341⟩,⟨(R u121 Z2544 121),(R Z6982 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3738⟩,⟨⟨(R Z515 u12 12),Z5290,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1732,(R Z5803 u114 114),Z1732,Z1732⟩,⟨Z2853,(R Z7354 u28 28),Z2853,Z2853⟩,(R Z4191 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5385 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2093 57),Z6098,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7607,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4912 u84 84)⟩,⟨⟨Z1056,Z5491,Z1056,Z1056⟩,⟨(R (R Z2316 u46 46) u61 61),Z6713,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3449,(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5204 u90 90),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5728 u102 102),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u116 Z2642 116),Z7060,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3784⟩,⟨⟨(R u76 Z583 76),Z5308,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u36 Z1825 36),(R Z5827 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2908,(R Z7457 u44 44),Z2908,Z2908⟩,(R Z4299 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5401 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6202,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7723 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4945 u90 90)⟩,⟨⟨Z1114,(R (R Z5606 u96 96) u102 102),Z1114,Z1114⟩,⟨(R u126 Z2380 126),(R Z6841 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5117 u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,(R (R Z5626 u96 96) u114 114),Z1187,Z1187⟩,⟨(R u103 Z2438 103),(R Z6891 u28 28),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R Z5245 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1608 30),(R Z5755 u114 114),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7134 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3835⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5871,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7524 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4459 u96 96)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5435 u96 96),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z2210 u44 44),(R Z6410 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,(R Z7762 u28 28),Z3351,Z3351⟩,(R Z4986 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5151 u84 84) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1250 57),(R (R Z5642 u96 96) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2498,(R Z6936 u28 28),Z2498,Z2498⟩,Z3707⟩,⟨⟨Z460,Z5275,Z460,Z460⟩,⟨(R u65 Z1701 65),Z5789,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2827,(R Z7283 u44 44),Z2827,Z2827⟩,Z3882⟩,⟨⟨Z682,(R Z5373 u90 90),Z682,Z682⟩,⟨(R u36 Z2041 36),(R Z6014 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3034 57),(R Z7578 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4639⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5464,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u76 Z2272 76),Z6598,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3417,(R Z7814 u44 44),Z3417,Z3417⟩,Z5027⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5182 u84 84) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1372,(R Z5714 u102 102),Z1372,Z1372⟩,⟨(R u121 Z2551 121),(R Z6995 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3758⟩,⟨⟨(R u76 Z523 76),Z5294,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5813,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u103 Z2859 103),(R Z7401 u28 28),(R u103 Z2859 103),(R u103 Z2859 103)⟩,Z4239⟩,⟨⟨(R u7 Z720 7),(R Z5389 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2115 121),(R Z6130 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3105 116),(R Z7633 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4921 u90 90)⟩,⟨⟨Z1077,Z5504,Z1077,Z1077⟩,⟨Z2325,Z6788,Z2325,Z2325⟩,Z3475,Z5047⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5209 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1490 93),(R Z5733 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 Z2646 116),(R Z7072 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3792⟩,⟨⟨(R u76 Z587 76),(R (R Z5316 u90 90) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5837,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u116 Z2917 116),(R Z7475 u44 44),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4319 u96 96)⟩,⟨⟨(R u65 Z843 65),(R (R Z5405 u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2167,Z6234,Z2167,Z2167⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7738 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4949 u90 90)⟩,⟨⟨(R Z1124 u94 94),(R Z5610 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u126 Z2393 126),(R Z6845 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3564,(R (R (R Z5077 u84 84) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5121 u84 84) u96 96) u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1200,(R Z5630 u96 96),Z1200,Z1200⟩,⟨(R Z2450 u79 79),Z6895,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3656⟩,⟨⟨(R u65 Z421 65),(R Z5260 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5766,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2757,Z7207,Z2757,Z2757⟩,Z3854⟩,⟨⟨Z652,(R (R Z5350 u90 90) u96 96),Z652,Z652⟩,⟨(R (R Z1950 u46 46) u54 54),Z5966,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7530 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4527 u102 102)⟩,⟨⟨Z922,(R Z5439 u96 96),Z922,Z922⟩,⟨Z2222,Z6446,Z2222,Z2222⟩,⟨Z3373,(R Z7772 u44 44),Z3373,Z3373⟩,(R Z4990 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5159 u84 84) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1276 121),(R Z5646 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2505 u128 128),Z6941,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3713⟩,⟨⟨(R u76 Z470 76),(R Z5279 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1712,Z5793,Z1712,Z1712⟩,⟨Z2836,Z7301,Z2836,Z2836⟩,(R Z4059 u90 90)⟩,⟨⟨Z693,(R Z5377 u90 90),Z693,Z693⟩,⟨Z2050,Z6038,Z2050,Z2050⟩,⟨(R u121 Z3048 121),(R Z7589 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4671⟩,⟨⟨Z982,Z5473,Z982,Z982⟩,⟨Z2280,(R Z6614 u44 44),Z2280,Z2280⟩,⟨Z3427,(R Z7833 u44 44),Z3427,Z3427⟩,Z5034⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5195 u90 90) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1379,(R (R Z5719 u102 102) u114 114),Z1379,Z1379⟩,⟨(R (R Z2584 u52 52) u58 58),Z7003,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3762⟩,⟨⟨(R u76 Z575 76),(R Z5298 u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u36 Z1767 36),(R Z5817 u114 114),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u103 Z2868 103),(R Z7413 u28 28),(R u103 Z2868 103),(R u103 Z2868 103)⟩,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨Z758,(R Z5393 u90 90),Z758,Z758⟩,⟨(R u121 Z2123 121),Z6146,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),(R Z7689 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4933⟩,⟨⟨(R u30 Z1084 30),(R (R Z5598 u96 96) u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2334,(R Z6802 u44 44),Z2334,Z2334⟩,Z3505,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5215,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5738 u102 102) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2665,(R Z7078 u44 44),Z2665,Z2665⟩,Z3806⟩,⟨⟨(R u76 Z591 76),(R Z5320 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1888,(R Z5842 u114 114),Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z7493,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4359⟩,⟨⟨(R u65 Z851 65),(R Z5409 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2177,Z6298,Z2177,Z2177⟩,⟨(R Z3263 u125 125),(R (R Z7744 u28 28) u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4956⟩,⟨⟨(R u7 Z1132 7),(R Z5614 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2404,Z6858,Z2404,Z2404⟩,Z3572,(R (R Z5081 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5086 u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),(R (R Z5619 u96 96) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2427 u39 39),Z6884,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3613⟩,⟨⟨(R u7 Z341 7),(R Z5238 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5744 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R Z7097 u28 28),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩,Z3826⟩,⟨⟨(R u76 Z596 76),(R Z5325 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u103 Z1908 103),Z5850,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u121 Z2949 121),Z7514,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4439 u96 96)⟩,⟨⟨Z871,(R Z5414 u90 90),Z871,Z871⟩,⟨Z2187,(R Z6334 u44 44),Z2187,Z2187⟩,⟨Z3324,(R (R Z7750 u28 28) u44 44),Z3324,Z3324⟩,Z4965⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5126 u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5635 u96 96),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6920,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3670⟩,⟨⟨(R u65 Z430 65),(R Z5265 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1674 1),(R Z5776 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2771 u125 125),Z7241,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3862⟩,⟨⟨(R u30 Z658 30),(R (R Z5366 u90 90) u102 102),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5986,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u57 Z3021 57),Z7545,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4575⟩,⟨⟨Z942,(R Z5455 u102 102),Z942,Z942⟩,⟨Z2237,Z6490,Z2237,Z2237⟩,⟨Z3384,Z7800,Z3384,Z3384⟩,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5171 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1294 30),(R Z5651 u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u57 Z2515 57),(R Z6961 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3733⟩,⟨⟨Z493,Z5287,Z493,Z493⟩,⟨(R u36 Z1724 36),Z5799,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2850 u39 39),Z7327,(R Z2850 u39 39),(R Z2850 u39 39)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R Z703 u94 94),(R Z5382 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z7594 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z1046,Z5483,Z1046,Z1046⟩,⟨Z2295,(R Z6674 u44 44),Z2295,Z2295⟩,⟨Z3445,Z7847,Z3445,Z3445⟩,Z5040⟩⟩,⟨⟨⟨Z269,(R Z5201 u90 90),Z269,Z269⟩,⟨Z1392,(R Z5725 u102 102),Z1392,Z1392⟩,⟨(R Z2634 u52 52),Z7024,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3780⟩,⟨⟨(R u76 Z580 76),Z5303,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5822,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7445 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u76 Z797 76),(R Z5398 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z3231,(R Z7701 u44 44),Z3231,Z3231⟩,(R Z4942 u90 90)⟩,⟨⟨Z1105,(R (R Z5603 u96 96) u102 102),Z1105,Z1105⟩,⟨(R Z2345 u125 125),(R Z6829 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3519,(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5097 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),(R Z5623 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u103 Z2432 103),Z6888,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3644⟩,⟨⟨Z387,(R Z5242 u96 96),Z387,Z387⟩,⟨(R Z1574 u29 29),(R Z5750 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3830⟩,⟨⟨(R Z620 u29 29),(R (R Z5343 u90 90) u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1928,(R Z5859 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z7519,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4451 u96 96)⟩,⟨⟨Z882,(R (R Z5432 u96 96) u102 102),Z882,Z882⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨Z3337,(R (R Z7755 u28 28) u44 44),Z3337,Z3337⟩,(R Z4983 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5145 u84 84) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R (R Z5639 u96 96) u114 114),Z1235,Z1235⟩,⟨Z2485,Z6926,Z2485,Z2485⟩,Z3675⟩,⟨⟨Z450,Z5269,Z450,Z450⟩,⟨(R u65 Z1695 65),Z5784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z7253 u28 28) u44 44),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3875⟩,⟨⟨(R u30 Z666 30),(R (R Z5370 u90 90) u102 102),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6002,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z3031 57),(R Z7561 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4623⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5460 u102 102),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2241,(R (R Z6554 u28 28) u44 44),Z2241,Z2241⟩,⟨Z3390,Z7809,Z3390,Z3390⟩,Z5019⟩⟩,⟨⟨⟨Z141,(R Z5176 u84 84),Z141,Z141⟩,⟨Z1358,(R (R Z5711 u102 102) u114 114),Z1358,Z1358⟩,⟨(R u121 Z2547 121),(R Z6988 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨(R Z518 u12 12),Z5291,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5804 u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u103 Z2854 103),(R Z7355 u28 28),(R u103 Z2854 103),(R u103 Z2854 103)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z5386 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7608 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4914 u84 84)⟩,⟨⟨(R u93 Z1058 93),(R Z5494 u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469,(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5205 u90 90),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u93 Z1484 93),(R Z5730 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 Z2643 116),Z7061,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3786⟩,⟨⟨(R u76 Z584 76),Z5309,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u36 Z1831 36),Z5828,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 Z2910 116),(R Z7464 u44 44),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4303 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5402 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6206,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7733 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨Z1115,(R (R Z5607 u96 96) u102 102),Z1115,Z1115⟩,⟨(R u126 Z2384 126),(R Z6842 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3546,(R Z5072 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5118 u84 84) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z5627 u96 96),Z1193,Z1193⟩,⟨Z2439,Z6892,Z2439,Z2439⟩,Z3651⟩,⟨⟨(R u1 Z404 1),(R Z5246 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u30 Z1609 30),Z5757,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2745 u61 61),(R Z7136 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3837⟩,⟨⟨Z632,(R (R Z5347 u90 90) u96 96),Z632,Z632⟩,⟨(R Z1947 u54 54),Z5954,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2962 121),(R Z7526 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4463 u96 96)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5436 u96 96),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z2212 u44 44),Z6418,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R (R Z7763 u28 28) u44 44),Z3352,Z3352⟩,(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5152 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1251 57),(R Z5643 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2501 u128 128),Z6938,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3708⟩,⟨⟨(R Z461 u12 12),Z5276,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5790 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2829,(R Z7297 u28 28),Z2829,Z2829⟩,Z3883⟩,⟨⟨Z683,(R Z5374 u90 90),Z683,Z683⟩,⟨(R u36 Z2042 36),Z6018,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3045 121),Z7581,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4647⟩,⟨⟨Z971,(R Z5467 u114 114),Z971,Z971⟩,⟨Z2274,Z6602,Z2274,Z2274⟩,⟨Z3422,(R Z7823 u44 44),Z3422,Z3422⟩,Z5028⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5186 u84 84),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1373,(R Z5715 u102 102),Z1373,Z1373⟩,⟨(R Z2556 u114 114),(R Z6996 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3759⟩,⟨⟨(R u76 Z529 76),Z5295,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5814,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2862,Z7403,Z2862,Z2862⟩,Z4243⟩,⟨⟨(R u7 Z722 7),(R Z5390 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 Z2117 121),Z6134,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3106 116),(R Z7647 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4924 u96 96)⟩,⟨⟨Z1079,Z5506,Z1079,Z1079⟩,⟨Z2326,(R Z6789 u44 44),Z2326,Z2326⟩,Z3498,Z5052⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z5211 u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5735 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u116 Z2647 116),Z7074,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3801⟩,⟨⟨(R u76 Z588 76),(R Z5317 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5838 u114 114),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u116 Z2923 116),(R Z7479 u44 44),(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4327 u102 102)⟩,⟨⟨(R u65 Z845 65),(R (R Z5406 u90 90) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2169,Z6242,Z2169,Z2169⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7741 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4950 u90 90)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5611 u96 96) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2396 u102 102),(R Z6847 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3568,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5122 u84 84) u96 96),Z35,Z35⟩,⟨Z1203,(R Z5631 u96 96),Z1203,Z1203⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,Z3658⟩,⟨⟨(R u65 Z422 65),(R Z5261 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z5768 u114 114),Z1659,Z1659⟩,⟨(R Z2766 u125 125),Z7208,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3858⟩,⟨⟨Z653,(R (R Z5351 u90 90) u96 96),Z653,Z653⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5970,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7534,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4531 u102 102) u114 114)⟩,⟨⟨Z926,(R Z5440 u96 96),Z926,Z926⟩,⟨Z2223,Z6462,Z2223,Z2223⟩,⟨Z3375,(R Z7778 u44 44),Z3375,Z3375⟩,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5160 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),(R Z5647 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2506 u128 128),(R Z6942 u44 44),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3716⟩,⟨⟨(R u76 Z477 76),Z5281,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u36 Z1715 36),Z5794,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2843,Z7302,Z2843,Z2843⟩,(R Z4071 u96 96)⟩,⟨⟨Z696,(R Z5378 u90 90),Z696,Z696⟩,⟨(R Z2054 u39 39),Z6042,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z3055 121),(R Z7590 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4683 u114 114)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5474,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u76 Z2281 76),Z6626,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3428,Z7834,Z3428,Z3428⟩,Z5035⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5197 u90 90) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1388,(R Z5721 u102 102),Z1388,Z1388⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7012 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u76 Z576 76),(R Z5299 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u36 Z1773 36),Z5818,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2873 u87 87),Z7418,(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R Z4273 u90 90)⟩,⟨⟨Z774,(R Z5394 u90 90),Z774,Z774⟩,⟨(R u121 Z2125 121),Z6150,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3205 126),(R Z7690 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4935⟩,⟨⟨(R u30 Z1087 30),(R (R Z5599 u96 96) u102 102),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2336,(R Z6808 u28 28),Z2336,Z2336⟩,Z3509,(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5216 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5739 u102 102) u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 Z2697 116),(R Z7085 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3808⟩,⟨⟨(R u76 Z592 76),(R (R Z5321 u90 90) u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1893 u39 39),Z5844,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z2945 57),(R Z7497 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4427 u96 96) u102 102)⟩,⟨⟨(R u65 Z853 65),(R Z5410 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2180,Z6302,Z2180,Z2180⟩,⟨Z3317,(R Z7745 u28 28),Z3317,Z3317⟩,Z4957⟩,⟨⟨(R u7 Z1135 7),(R Z5615 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2407,(R Z6859 u44 44),Z2407,Z2407⟩,Z3574,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27044 ok27044)
