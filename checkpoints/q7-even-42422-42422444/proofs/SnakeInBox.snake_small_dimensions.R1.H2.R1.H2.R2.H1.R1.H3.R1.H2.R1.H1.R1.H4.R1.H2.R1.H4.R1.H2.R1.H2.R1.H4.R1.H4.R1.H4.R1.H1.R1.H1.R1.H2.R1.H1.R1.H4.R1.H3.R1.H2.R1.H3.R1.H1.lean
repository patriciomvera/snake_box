import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s33455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151744991243) (lf 57349) (lf 57349)) (node (lf 3154468903) (lf 1026943867054456860) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 9150611986836148224064) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1126035161941164210) (lf 855777397084340236) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695889) (lf 1035927976698888203) (lf 1695889) (lf 1695889)) (node (lf 1126004372998078618) (lf 1008923970718318632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675210) (lf 1035945569153761366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 122056126218266) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477275) (lf 9329000532) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217821732469624815622) (lf 8486466138791496826924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9445746397716005126304) (lf 1130494776941264932) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522875) (lf 127554489745446) (lf 3522875) (lf 3522875))) (node (node (lf 56628540153895) (lf 837764092583575580) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698537163) (lf 8043645209526441345082) (lf 14698537163) (lf 14698537163)) (node (lf 8121032777) (lf 1044957167193227358) (lf 8121032777) (lf 8121032777)) (node (lf 3359083) (lf 127556637229126) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106663500660870) (lf 105557411561483) (lf 106663500660870) (lf 106663500660870)) (node (lf 4362477615) (lf 981879282806915112) (lf 4362477615) (lf 4362477615)) (node (lf 122610110881943) (lf 9150548940839411433544) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 8560226075896518934540) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 102263910383674) (lf 2214731785) (lf 2214731785)) (node (lf 105015911309471) (lf 1117018059967332392) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034775) (lf 1035951066711900256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 96767761055776) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 1008926172358901850) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 7084387493895012302902) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304280612) (lf 138001461362730) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 127554758180906) (lf 3293511) (lf 3293511))) (node (node (lf 57727649128487) (lf 1008906378532012060) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832672909) (lf 1116994970223018042) (lf 14832672909) (lf 14832672909)) (node (lf 1630362445917274154) (lf 87970057289736) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3473779) (lf 972886383914582086) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9740061023700435124228) (lf 136347495235595) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691405347) (lf 102260219002920) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603593) (lf 1008923970718318676) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708339416) (lf 12751912982) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1812127763) (lf 1035933476472012864) (lf 1812127763) (lf 1812127763)) (node (lf 140750441922736) (lf 8043618180232095678508) (lf 140750441922736) (lf 140750441922736)) (node (lf 1008928926708973774) (lf 1130514566271811592) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473693) (lf 7305793446681575456800) (lf 3473693) (lf 3473693))) (node (node (lf 10625756967207516225552) (lf 123154631311456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852041) (lf 900819986669961270) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214755541699262988326) (lf 1130531061630828592) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 999903582692818992) (lf 3490133) (lf 3490133))) (node (node (lf 102816082649251) (lf 963875879145439260) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 1116994970223198266) (lf 14027448519) (lf 14027448519)) (node (lf 16040706222) (lf 12751798280) (lf 16040706222) (lf 16040706222)) (node (lf 3441021) (lf 1071965576119238724) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 94565113888779) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 1116998268757737512) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 1117018059967332436) (lf 16711885015) (lf 16711885015)) (node (lf 25636552798) (lf 7969885235038023893014) (lf 25636552798) (lf 25636552798))) (node (node (lf 1777825) (lf 1026930675532202056) (lf 1777825) (lf 1777825)) (node (lf 15235375299) (lf 8043681230626878980140) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 1130514567211335702) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522857) (lf 108862657576996) (lf 3522857) (lf 3522857))) (node (node (lf 12013854883) (lf 136347495776267) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 8412679167994082541622) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076843046387410583718) (lf 138003206357080) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277151) (lf 13557547082) (lf 3277151) (lf 3277151))) (node (node (lf 90673421238059478307651596) (lf 119852807913500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573321) (lf 8265105220901695832128) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 7969885227341442498568) (lf 974931) (lf 974931)) (node (lf 100064618266652) (lf 1071975471858253894) (lf 100064618266652) (lf 100064618266652))))) (node (node (node (node (lf 548869) (lf 7113768971) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 1035953265466703900) (lf 16040468655) (lf 16040468655)) (node (lf 48934106587207) (lf 963880277192114248) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 12751831052) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 1116992771199516683) (lf 1302663) (lf 1302663)) (node (lf 4362575931) (lf 1117010363385823272) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956382669815962) (lf 8486511200076538052698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 130854635651098) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521677) (lf 981902375571374166) (lf 51129505521677) (lf 51129505521677)) (node (lf 127007083520195) (lf 8412697176895033917484) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913040483) (lf 792724801734443046) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7969876236634862157862) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120685952352403462) (lf 963864884028997660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027415749) (lf 9150449853951027707962) (lf 14027415749) (lf 14027415749)) (node (lf 128108608659657) (lf 5682272789415183171592) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506539) (lf 15973564490) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483134469) (lf 117656804573224) (lf 2483134469) (lf 2483134469)) (node (lf 35737416572945) (lf 1116987273641295912) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211661586583) (lf 9150566955237920948296) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1071941383776059414) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 900825483422728203) (lf 5436088337) (lf 5436088337)) (node (lf 864796144299262110) (lf 7084369473998944649260) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087639) (lf 9150621013826612281444) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 1071953479075233824) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 1026940571136852058) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874311) (lf 8486340043499488362550) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132933) (lf 1130525563669954602) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195211) (lf 7969885246033140170794) (lf 3195211) (lf 3195211))) (node (node (lf 57727649128457) (lf 1116992771199516700) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062963874826322060) (lf 8486466146488078221370) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 893035) (lf 855775197792616456) (lf 893035) (lf 893035)) (node (lf 3375481) (lf 130855441252426) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205152083120300038) (lf 864785690750451723) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12550856883) (lf 1026922976333217832) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 1117010363385823316) (lf 66526426882121) (lf 66526426882121)) (node (lf 958525) (lf 118757322850326) (lf 958525) (lf 958525))) (node (node (lf 10256777044239291965446) (lf 1116998268757737483) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1597507) (lf 9150422824656682041388) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 1130531058946473992) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211553) (lf 7969930276531855818784) (lf 3211553) (lf 3211553))) (node (node (lf 15100813457) (lf 1035953265466703883) (lf 15100813457) (lf 15100813457)) (node (lf 114912455614661) (lf 8412616117599299239990) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777063) (lf 16845946950) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 7969885249331675054128) (lf 3490135) (lf 3490135))) (node (node (lf 837765199679471754) (lf 1035933474257109020) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 8265042170506912530496) (lf 14966972619) (lf 14966972619)) (node (lf 7315726385) (lf 114358336749576) (lf 7315726385) (lf 7315726385)) (node (lf 3359103) (lf 1071971073677459524) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9887652997286160605194) (lf 1116987274916986924) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1107989974220161174) (lf 1026930672914726952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885001) (lf 8265123247394833252438) (lf 16711885001) (lf 16711885001)) (node (lf 17249018081) (lf 8560262110191096102934) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437673631771) (lf 109960491778120) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953868501719538221060) (lf 900814490588217388) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025179297) (lf 16845586458) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 7969930278730879074340) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 102258474024988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 9150566945342316298294) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274597) (lf 16846274750) (lf 7047274597) (lf 7047274597)) (node (lf 3490145) (lf 15570813032) (lf 3490145) (lf 3490145))) (node (node (lf 95119232770189) (lf 7114227740) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 9150548936441364922432) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 8191264170624869285896) (lf 679987) (lf 679987)) (node (lf 102258473926667) (lf 8560226109981379395658) (lf 102258473926667) (lf 102258473926667))))) (node (node (node (node (lf 548883) (lf 136348770959388) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 1117019159478976540) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1035937872303784008) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 122055186694156) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 102263910203450) (lf 1695903) (lf 1695903)) (node (lf 4362575901) (lf 119853881704488) (lf 4362575901) (lf 4362575901)) (node (lf 6241869853) (lf 1026940568922259546) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 1071965573300666394) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 1026938371845161046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 1008900881645305900) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504023779) (lf 138001461329958) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 1071975469710770214) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 94565113888796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722117) (lf 8412616119798322495546) (lf 14832722117) (lf 14832722117)) (node (lf 128108541542600) (lf 7231799291609604079624) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408241) (lf 15973613648) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 123151745089547) (lf 188423) (lf 188423)) (node (lf 106114751783085) (lf 100061195714600) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061571270) (lf 9150593976835685220424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264583256) (lf 7674566193072293806102) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 963875882433953856) (lf 11879456909) (lf 11879456909)) (node (lf 175926223011888) (lf 8043600165833586163756) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376054815) (lf 1130485978969063432) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 114359947362336) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 119856096428122) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 864791189650931766) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062977070778040484) (lf 138001461411888) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211601) (lf 12752126000) (lf 3211601) (lf 3211601))) (node (node (lf 58827831877675) (lf 963872580610506780) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 981886980462428218) (lf 1695823) (lf 1695823)) (node (lf 892973) (lf 93467615510536) (lf 892973) (lf 892973)) (node (lf 3473785) (lf 999917877283504216) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 963864884028997643) (lf 106507) (lf 106507)) (node (lf 1458340) (lf 900825483422728232) (lf 1458340) (lf 1458340)) (node (lf 66526963769417) (lf 119853881704532) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711431637323710524) (lf 891817189890899990) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14429905047) (lf 963880277192015879) (lf 14429905047) (lf 14429905047)) (node (lf 13356277955) (lf 8043645201829859950636) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 138001461116940) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 1117018059967332363) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 963870381587464246) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526599) (lf 16846143582) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 8560226095687728234544) (lf 3359067) (lf 3359067))) (node (node (lf 26941055131661) (lf 963880277192015900) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 9150485886046581620800) (lf 16040845519) (lf 16040845519)) (node (lf 202317388120112) (lf 15973023752) (lf 202317388120112) (lf 202317388120112)) (node (lf 3473791) (lf 1071984267817189444) (lf 3473791) (lf 3473791)))) (node (node (node (lf 385055) (lf 100064618512438) (lf 385055) (lf 385055)) (node (lf 1414163272303001642) (lf 117653516222504) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12765570287955625001034) (lf 9150566962934502342742) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162371) (lf 855771900465643546) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 117657073008724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 1008900880974118956) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961617) (lf 1130517866014703642) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 1071953479477887014) (lf 3178801) (lf 3178801))) (node (node (lf 10773348921001831055364) (lf 117653515862044) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560226109437932765320) (lf 9150593966940080570422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274569) (lf 1130525565549002822) (lf 7047274569) (lf 7047274569)) (node (lf 3391845) (lf 118760409858116) (lf 3391845) (lf 3391845))) (node (node (lf 792728653582860428) (lf 1035945568885194780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 981890278997311552) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 8560289124092278980616) (lf 2023635) (lf 2023635)) (node (lf 109960491499548) (lf 8191327260602071187536) (lf 109960491499548) (lf 109960491499548))))) (node (node (node (node (lf 1597575) (lf 100064618266664) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 864785690750451752) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 8265105225299742343240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 1026922978950807610) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405471) (lf 123152416636968) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 1117012562409242714) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 1071978767440396314) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 117654858416139) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489772093574) (lf 9150611975841031946284) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007331) (lf 1130517866820010022) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 855780697632538666) (lf 3162439) (lf 3162439))) (node (node (lf 26940786663461) (lf 900819985864507420) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906513093) (lf 963872580610719802) (lf 15906513093) (lf 15906513093)) (node (lf 59930565173323) (lf 6272586614173472079880) (lf 59930565173323) (lf 59930565173323)) (node (lf 3506545) (lf 127558247841886) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1237127) (lf 9060565032) (lf 1237127) (lf 1237127)) (node (lf 105564995960976) (lf 1035927976698888232) (lf 105564995960976) (lf 105564995960976)) (node (lf 9076798002144061472918) (lf 1035937872572366920) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 91269531746326) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940553) (lf 1008911876090232843) (lf 14026940553) (lf 14026940553)) (node (lf 106115691323553) (lf 7084387488397454164012) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 1130496974085505032) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 15973220384) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 1026943869403299936) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 8412580088802280210486) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 1130517867491098672) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 118759067680816) (lf 3375445) (lf 3375445))) (node (node (lf 90068884478223274941366282) (lf 102261695397916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1008908578226700346) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 96766150443016) (lf 1941677) (lf 1941677)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 1396180759362289686) (lf 1008911876090232872) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136904298930391) (lf 123152416637012) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 130854635618326) (lf 2105581) (lf 2105581))) (node (node (lf 1777815) (lf 1008916274136809479) (lf 1777815) (lf 1777815)) (node (lf 13624729795) (lf 864785693569187884) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 1130496975025029142) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260711) (lf 855780697229885476) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 1035927976699134006) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805189808295) (lf 138001864179780) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 1071975470381858864) (lf 3490139) (lf 3490139))) (node (node (lf 33538393350181) (lf 1035937872303685660) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223433) (lf 1026926274868314176) (lf 6510223433) (lf 6510223433)) (node (lf 974965) (lf 7969876220142187741192) (lf 974965) (lf 974965)) (node (lf 109960223064075) (lf 8560226107782356140102) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1187979) (lf 981884783653765174) (lf 1187979) (lf 1187979)) (node (lf 105015911276699) (lf 126450682986536) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 9150593984532266614870) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 1071950180137648154) (lf 3285391) (lf 3285391))) (node (node (lf 119857371897994) (lf 125353654517844) (lf 119857371897994) (lf 119857371897994)) (node (lf 1630279) (lf 1116987273641623596) (lf 1630279) (lf 1630279)) (node (lf 141302345375905) (lf 1130500274231050272) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359035) (lf 111061815083046) (lf 3359035) (lf 3359035))) (node (node (lf 15369347237) (lf 126450682626076) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 1116992771199942710) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047258185) (lf 138004682850378) (lf 7047258185) (lf 7047258185)) (node (lf 3539301) (lf 111063962566726) (lf 3539301) (lf 3539301))) (node (node (lf 1062946280693858444) (lf 1026940568519524380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1008911876761583680) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 1071941383104970764) (lf 2056371) (lf 2056371)) (node (lf 117656804573212) (lf 8560289168072744091736) (lf 117656804573212) (lf 117656804573212)))))) (node (node (node (node (node (lf 90117) (lf 125351036682251) (lf 90117) (lf 90117)) (node (lf 11879702699) (lf 1035951066443415580) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879364) (lf 1035933474525855808) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991349) (lf 1071950179198124044) (lf 991349) (lf 991349))) (node (node (lf 1302667) (lf 100062672109579) (lf 1302667) (lf 1302667)) (node (lf 1126004372998013082) (lf 1026938369496236072) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675162) (lf 9150621006130030886998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 127553684439066) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521691) (lf 136348502523988) (lf 51129505521691) (lf 51129505521691)) (node (lf 98531217821735768226848774) (lf 963864885371519020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9445746397715736690848) (lf 1130500274499485732) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3350935) (lf 15973269542) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 864785690750451740) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 8265006138411358617658) (lf 14698504387) (lf 14698504387)) (node (lf 8121032745) (lf 130856782831710) (lf 8121032745) (lf 8121032745)) (node (lf 3391851) (lf 15973531718) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 105562444922920) (lf 872488965) (lf 872488965)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415303) (lf 8265123239698251857992) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 8560262104693537964044) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 1116994970222805003) (lf 3288473609) (lf 3288473609)) (node (lf 7084410014100092207262) (lf 126450951569448) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338139) (lf 9150621011627589025888) (lf 6510338139) (lf 6510338139)) (node (lf 3244303) (lf 7231916398394055458848) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 8043618185729653817398) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076771388835266596) (lf 1130512369530224682) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 15973302314) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 1026920777309929500) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906414733) (lf 8043744288718243676218) (lf 15906414733) (lf 15906414733)) (node (lf 13355929156955920744490) (lf 90169080578056) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3506547) (lf 999907981678854214) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499315) (lf 963872580610506792) (lf 1499315) (lf 1499315)) (node (lf 66526426882133) (lf 1026938369496236116) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200363224) (lf 107762206408726) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 1237015) (lf 1035933474257109003) (lf 1237015) (lf 1237015)) (node (lf 140750441922720) (lf 8264979109117012951084) (lf 140750441922720) (lf 140750441922720)) (node (lf 8265145767599913156766) (lf 1130517864806744072) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490077) (lf 7969876233336327274528) (lf 3490077) (lf 3490077))) (node (node (lf 12953329823) (lf 1117015861950873696) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 7896107283534492270646) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643271) (lf 130853695823920) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 7305793455477668479024) (lf 3539285) (lf 3539285))) (node (node (lf 6862972516324592599178) (lf 981890277923356700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 900825484228100160) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 107761266884616) (lf 131407076245678) (lf 131407076245678)) (node (lf 3473789) (lf 7969903274725300846660) (lf 3473789) (lf 3473789)))) (node (node (node (lf 80999653353768227677749252) (lf 94567328989228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802505322647) (lf 109956800512040) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 126450951569492) (lf 136904298930377) (lf 136904298930377)) (node (lf 3129462) (lf 1071965573032230934) (lf 3129462) (lf 3129462))) (node (node (lf 1777801) (lf 1035937874518523976) (lf 1777801) (lf 1777801)) (node (lf 8338874188302428700867) (lf 8265042159511796252716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 1130517865746268182) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195179) (lf 114360215797796) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 136348770959466) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 963870382929657910) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 138003609010270) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 13960200272) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238057828838834188) (lf 123151745450012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206729) (lf 8412679173491640680512) (lf 15101206729) (lf 15101206729)) (node (lf 974899) (lf 8191246156226359771144) (lf 974899) (lf 974899)) (node (lf 100059182235659) (lf 8560289158177139441734) (lf 100059182235659) (lf 100059182235659))))) (node (node (node (node (lf 155659) (lf 9329000476) (lf 155659) (lf 155659)) (node (lf 11745452199) (lf 125351439925276) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 981894675970031688) (lf 52232775721031) (lf 52232775721031)) (node (lf 991351) (lf 108861046964236) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 1433735) (lf 1433735)) (node (lf 4094124077) (lf 1008926169741606952) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1008926170412744794) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 1071964473789022234) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799962124) (lf 981902375839809622) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023060679) (lf 8486484153190006341676) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181475939) (lf 1130500274633703462) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 7969930279830390702118) (lf 3473729) (lf 3473729))) (node (node (lf 127005875298467) (lf 981879282806915100) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832771275) (lf 900822185693216826) (lf 14832771275) (lf 14832771275)) (node (lf 136904835915977) (lf 6272568599774962565128) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539307) (lf 118761215164496) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630618117) (lf 117657073008680) (lf 4630618117) (lf 4630618117)) (node (lf 4362477609) (lf 837769590141796392) (lf 4362477609) (lf 4362477609)) (node (lf 135804653068487) (lf 8412724213885960978504) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 87970996813846) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 900825487919087680) (lf 5436219409) (lf 5436219409)) (node (lf 864796144030826654) (lf 7379517379178834346028) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087631) (lf 1117018059967381604) (lf 6376087631) (lf 6376087631)) (node (lf 3162391) (lf 12751994912) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 1035947767908483083) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453641) (lf 837769593363054646) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132901) (lf 11812118576) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244363) (lf 1071965574374408234) (lf 3244363) (lf 3244363))) (node (node (lf 10920940892388331929636) (lf 864793387331960860) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062970472298791052) (lf 9150548933142830039098) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7315742821) (lf 7231871349203642138632) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 972891881472720976) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490069641) (lf 900814492534374444) (lf 13490069641) (lf 13490069641)) (node (lf 12282388643) (lf 1035930175722176552) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1008926169741606996) (lf 53332287332425) (lf 53332287332425)) (node (lf 893021) (lf 122055857782806) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 1116998270033264704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 7379562415175108132908) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 138004682309640) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244321) (lf 1071971071261540384) (lf 3244321) (lf 3244321))) (node (node (lf 15101075617) (lf 1035953267949748324) (lf 15101075617) (lf 15101075617)) (node (lf 119310502125765) (lf 8486403093894271664182) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805324288199) (lf 16845979722) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 8191246178216592326704) (lf 3178841) (lf 3178841))) (node (node (lf 1417261) (lf 105560230330396) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8412616123096857378880) (lf 16040714443) (lf 16040714443)) (node (lf 7315529777) (lf 118756383326216) (lf 7315529777) (lf 7315529777)) (node (lf 3383707) (lf 8191327254005001420868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11611021453) (lf 837769595577647158) (lf 11611021453) (lf 11611021453)) (node (lf 1107986125593821334) (lf 1035937872303685672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570696) (lf 8412697199984778100822) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018049) (lf 1071975468637028374) (lf 17249018049) (lf 17249018049))) (node (node (lf 32437539397651) (lf 1117002667811340360) (lf 32437539397651) (lf 32437539397651)) (node (lf 11953940559313576148996) (lf 9150485875051465343020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345490641) (lf 138001461231642) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 93469628776486) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 105557411561500) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 8412724203990356328502) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755045) (lf 1130522266879852612) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 1949886) (lf 3514795) (lf 3514795))) (node (node (lf 130303739125925) (lf 136347495596060) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322158224) (lf 8265123235300205346880) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13651122103079349665842) (lf 7969930263337716285448) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 102263909990428) (lf 1071971074080112714) (lf 102263909990428) (lf 102263909990428))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 136347495776284) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 109958277005384) (lf 47834326425623) (lf 47834326425623)) (node (lf 974951) (lf 127552744914956) (lf 974951) (lf 974951))) (node (node (lf 1695919) (lf 963872584167505978) (lf 1695919) (lf 1695919)) (node (lf 4094009373) (lf 1117012562409111592) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 9150612001129799385178) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1071971070858887194) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606860) (lf 1026938372113596502) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7896134315035445444742) (lf 9150593961442522431532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 1071978768245702694) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981061849222) (lf 1116987273641295900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906463941) (lf 8486403096093294919738) (lf 15906463941) (lf 15906463941)) (node (lf 1117020816129425608) (lf 7453160220494521352200) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441009) (lf 122060286967896) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 125353386082344) (lf 319495) (lf 319495)) (node (lf 864788446912544912) (lf 981884780365135912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8191327264458147414166) (lf 8486529204579442917448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988130267224) (lf 7969714098252183502870) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940557) (lf 963875879145439243) (lf 14026940557) (lf 14026940557)) (node (lf 175926223011872) (lf 8264961094718503436332) (lf 175926223011872) (lf 175926223011872)) (node (lf 105784551419033653416149022) (lf 1130488177992351752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 118757993938976) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1117012563415990362) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 7896071254737473241142) (lf 48933703852101) (lf 48933703852101)) (node (lf 1044961022799544484) (lf 1130511270421233712) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244369) (lf 107763951239216) (lf 3244369) (lf 3244369))) (node (node (lf 58827831894059) (lf 981886979388424220) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 9150566947541339553850) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 7453250292487068925960) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 1044953873557291096) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 963864887586111532) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 105558753935400) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565960) (lf 1117012562409111636) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105595) (lf 972881983183716374) (lf 2105595) (lf 2105595))) (node (node (lf 963870386419851398) (lf 963880280480464968) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13624713411) (lf 8265006130714777223212) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 1130512367516958732) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 981884780365381686) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 16846225512) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 1071971072335282224) (lf 3391835) (lf 3391835))) (node (node (lf 33538124898341) (lf 981894675969933340) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 963875879145603136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317387923504) (lf 130854635503624) (lf 202317387923504) (lf 202317387923504)) (node (lf 3506559) (lf 1071967775276744774) (lf 3506559) (lf 3506559)))) (node (node (node (lf 647199) (lf 100064886947894) (lf 647199) (lf 647199)) (node (lf 1414163272303001626) (lf 119852807913512) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12765570287955625000986) (lf 8412724221582542372950) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3187075) (lf 1071944682579427354) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 119856096297044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 1026915279752036396) (lf 15369543875) (lf 15369543875)) (node (lf 123709890896033) (lf 1130522264061280282) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 12752044070) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 119852807553052) (lf 11611185315) (lf 11611185315)) (node (lf 8560262138234951729288) (lf 1026920777712959542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274537) (lf 1130531063107223622) (lf 7047274537) (lf 7047274537)) (node (lf 3424613) (lf 122058944790596) (lf 3424613) (lf 3424613))) (node (node (lf 1062946280693907620) (lf 117654858416156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 9150566950839874437184) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1071978766232436744) (lf 2023603) (lf 2023603)) (node (lf 9060384796) (lf 8560262142076933308496) (lf 9060384796) (lf 9060384796))))) (node (node (node (node (lf 1335435) (lf 100064886702120) (lf 1335435) (lf 1335435)) (node (lf 26941189365801) (lf 900814488306286632) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 8412679177889687191624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 7969876222341210996748) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 1035930175722176523) (lf 2214731789) (lf 2214731789)) (node (lf 106115691372719) (lf 1117015860944044072) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810651) (lf 8486529217773582450784) (lf 1810651) (lf 1810651)) (node (lf 3260685) (lf 91270202834976) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 1117010364392734806) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 1035922479409578028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1130525563401519142) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 108863060230186) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 100061195714588) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027366541) (lf 1008908577555513402) (lf 14027366541) (lf 14027366541)) (node (lf 59930565173291) (lf 84671522357256) (lf 59930565173291) (lf 59930565173291)) (node (lf 3539313) (lf 15973728350) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 7113867275) (lf 1368199) (lf 1368199)) (node (lf 105564995944592) (lf 100062672109608) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798001593970114710) (lf 9150620998433449492552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186392) (lf 1071950179869212694) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11879587985) (lf 1026926277217255488) (lf 11879587985) (lf 11879587985)) (node (lf 141300197744817) (lf 7379535393577343860780) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162959) (lf 1130500272620437512) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326235) (lf 936853186835775520) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293661) (lf 1035951068658057312) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 8486367065097252634678) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273252903) (lf 1130522265537675312) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 122057602613296) (lf 3391829) (lf 3391829))) (node (node (lf 90068884532267569981440010) (lf 1116994970222805020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 9150593969139103825978) (lf 6375989323) (lf 6375989323)) (node (lf 16040902862) (lf 7305703361494888349704) (lf 16040902862) (lf 16040902862)) (node (lf 3375485) (lf 7969885260326791331908) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1269899) (lf 1008900883859898412) (lf 1269899) (lf 1269899)) (node (lf 105015642841255) (lf 1026926274868150312) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 1117015860944044116) (lf 15101272279) (lf 15101272279)) (node (lf 2105565) (lf 7305793441184017317910) (lf 2105565) (lf 2105565))) (node (node (lf 10805764233) (lf 1008916276754251848) (lf 10805764233) (lf 10805764233)) (node (lf 14161600707) (lf 9150449846254446313516) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600452128) (lf 1130500273559961622) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 7674638258362913259556) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013061) (lf 100062672355382) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266394310) (lf 138001998397510) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 1071984266475012144) (lf 3539291) (lf 3539291))) (node (node (lf 26941055082509) (lf 109958276907036) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1035933474257272896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958563) (lf 8191237149027105013768) (lf 958563) (lf 958563)) (node (lf 2684583947) (lf 1071971073811677254) (lf 2684583947) (lf 2684583947)))) (node (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 105015911211163) (lf 7114227752) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8486529212276024311894) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 12751945754) (lf 3318163) (lf 3318163))) (node (node (lf 119859250946186) (lf 126452897726548) (lf 119859250946186) (lf 119859250946186)) (node (lf 56630687899719) (lf 8043744281021662281772) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746397716005191888) (lf 138001461280800) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391803) (lf 114360350015526) (lf 3391803) (lf 3391803))) (node (node (lf 125355869642914) (lf 7113867292) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175256455500754599946) (lf 7379562422871689527354) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047258153) (lf 1130525566220091472) (lf 7047258153) (lf 7047258153)) (node (lf 3359079) (lf 114362497499206) (lf 3359079) (lf 3359079))) (node (node (lf 1433647) (lf 1035947767908483100) (lf 1433647) (lf 1433647)) (node (lf 119861130453186) (lf 9150593972437638709312) (lf 119861130453186) (lf 119861130453186)) (node (lf 1859795) (lf 8191075021639542636556) (lf 1859795) (lf 1859795)) (node (lf 117653515763723) (lf 1071978771601145944) (lf 117653515763723) (lf 117653515763723)))))) (node (node (node (node (node (lf 155653) (lf 125353654517788) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 123152416636956) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262711230532) (lf 9150620994035402981440) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 958565) (lf 96766418878476) (lf 958565) (lf 958565))) (node (node (lf 1433739) (lf 100064887128118) (lf 1433739) (lf 1433739)) (node (lf 1126002723126591642) (lf 1035945568885194792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 1117010363385987158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 15973171226) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069837) (lf 136347495596043) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746396616225063072) (lf 138001461313572) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375425) (lf 130854635749414) (lf 3375425) (lf 3375425))) (node (node (lf 88858040197222780681601030) (lf 900814488306286620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439491) (lf 8412580091001303466042) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047028777) (lf 76974940848136) (lf 7047028777) (lf 7047028777)) (node (lf 3441003) (lf 114362765934666) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 109960223064104) (lf 2483101701) (lf 2483101701)) (node (lf 3288703017) (lf 1026915279751708712) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 8412697192288196706376) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1071975467965939724) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 1116994971498381370) (lf 5435957257) (lf 5435957257)) (node (lf 864796144299327662) (lf 1117019159478976552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338135) (lf 1117015860944126048) (lf 6510338135) (lf 6510338135)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 1008926172627337306) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 8264979114614571089974) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304034852) (lf 1130514568553513002) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408201) (lf 130854635782186) (lf 3408201) (lf 3408201))) (node (node (lf 26940786647049) (lf 1035927976698888220) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472298791108) (lf 8265105217603160948794) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1630361895557480490) (lf 7969732104954111623176) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539315) (lf 1044943977952641094) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605864921497911300) (lf 819749699509993516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1532083) (lf 981886979388424232) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 1035945568885194836) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 108861718052886) (lf 2056411) (lf 2056411))) (node (node (lf 10256632915856606773254) (lf 105560230330379) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231053472) (lf 8486340038001930223660) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1008928926708973726) (lf 1130522262853320712) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522845) (lf 8191237162221244547104) (lf 3522845) (lf 3522845))) (node (node (lf 15100813471) (lf 1117015860944044043) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745161) (lf 8043681236124437119030) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608643239) (lf 1556597) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359063) (lf 7969876242132420296752) (lf 3359063) (lf 3359063))) (node (node (lf 783720904639398026) (lf 1008911876090232860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 7896107289032050409536) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 108860778528776) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506557) (lf 7969930296323065118788) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9887580933094851559428) (lf 1116987274648551468) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855784546461073558) (lf 963880277192015912) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272265) (lf 1117019159478976596) (lf 15101272265) (lf 15101272265)) (node (lf 25636552798) (lf 7969930271034297679894) (lf 25636552798) (lf 25636552798))) (node (node (lf 118757994446984) (lf 1035937874786959432) (lf 118757994446984) (lf 118757994446984)) (node (lf 1613893) (lf 8412616112101741101100) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1130525562327777302) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260715) (lf 122056797306916) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 94560953106460) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 8412697182392592056374) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870067985174806694) (lf 138004280098920) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 14497071192) (lf 3408225) (lf 3408225))) (node (node (lf 97318390292645) (lf 125351037141020) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 8486466149786613104704) (lf 14027399313) (lf 14027399313)) (node (lf 811091) (lf 8560181037701221892104) (lf 811091) (lf 811091)) (node (lf 100064886702108) (lf 1071978770393186374) (lf 100064886702108) (lf 100064886702108))))) (node (node (node (node (lf 548875) (lf 136348502523932) (lf 548875) (lf 548875)) (node (lf 12819226795) (lf 1117018059967332380) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 1008916274136907848) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 864793387331960843) (lf 1695879) (lf 1695879)) (node (lf 4094124061) (lf 1026940568519524392) (lf 4094124061) (lf 4094124061)) (node (lf 6510321755) (lf 9150593986731289870426) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 7674737332057157451802) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875817996) (lf 1008923973335646294) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393151171) (lf 981879283881033772) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181492323) (lf 11141029926) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 8191327237512327004198) (lf 3506497) (lf 3506497))) (node (node (lf 127005875364007) (lf 1008900880973791260) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513099) (lf 7896107285733515526202) (lf 15906513099) (lf 15906513099)) (node (lf 136904835899593) (lf 6493929528659879837704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3285391) (lf 122059750096976) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 119856096297000) (lf 1105927) (lf 1105927)) (node (lf 3288670225) (lf 864791188308672552) (lf 3288670225) (lf 3288670225)) (node (lf 122609976533143) (lf 8486511190180933402696) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 855771900197208086) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731940489) (lf 105562176651328) (lf 9731940489) (lf 9731940489)) (node (lf 860289795624386718) (lf 819749695819005996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087583) (lf 1117019159479009382) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 107762877497376) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1035947770391609434) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 9150422830154240180278) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474179749) (lf 16845766704) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 8560226092389193351210) (lf 3342667) (lf 3342667))) (node (node (lf 10920940892388331929608) (lf 900822184887795740) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1062970471896088716) (lf 8412697184591615311930) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7315742765) (lf 7969741112153366380552) (lf 7315742765) (lf 7315742765)) (node (lf 3424633) (lf 999913479236993104) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576454) (lf 900814492802809900) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550824099) (lf 102261695397928) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1026940568519524436) (lf 66526963769429) (lf 66526963769429)) (node (lf 892989) (lf 127553416003606) (lf 892989) (lf 892989))) (node (node (lf 12282224791) (lf 109960223162440) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 864785692092792876) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1130491476795719692) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 8560262115688654241824) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079184) (lf 125351439925259) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 900819988146356278) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288167) (lf 16846028880) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277145) (lf 1071965574777061424) (lf 3277145) (lf 3277145))) (node (node (lf 26941055131685) (lf 1116998268757737500) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 8486403099391829803072) (lf 14966972615) (lf 14966972615)) (node (lf 7047094321) (lf 122054918258696) (lf 7047094321) (lf 7047094321)) (node (lf 3408255) (lf 8560262135479863541828) (lf 3408255) (lf 3408255)))) (node (node (node (lf 94567664820362) (lf 864791188308672523) (lf 94567664820362) (lf 94567664820362)) (node (lf 1107989974220062870) (lf 109958276907048) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 8486484176279750525014) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 1071978767171960854) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 1117002668079775816) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940565910847266820) (lf 963864884029325356) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123710025113761) (lf 1130512368456482842) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 96768163708966) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 109955994943516) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560262142083443769540) (lf 8486511180285328752694) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273498665) (lf 1130517868967493702) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539297) (lf 108864805060676) (lf 3539297) (lf 3539297))) (node (node (lf 97318390243469) (lf 1008923970718318620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 8412697187890150195264) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8560226073697495678984) (lf 2056439) (lf 2056439)) (node (lf 105557411463179) (lf 8560262138778398425162) (lf 105557411463179) (lf 105557411463179))))) (node (node (node (node (lf 1138823) (lf 94567060045864) (lf 1138823) (lf 1138823)) (node (lf 16040583343) (lf 819749693805658152) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 1117002666804412488) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 15973056524) (lf 974935) (lf 974935))) (node (node (lf 7600842271574581133446) (lf 981886979388424203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691405495) (lf 1026943867054456872) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321693) (lf 1035947768177016922) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 8560262112390119358490) (lf 3178765) (lf 3178765))) (node (node (lf 10478164998020239958028) (lf 1035945571099918422) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8486430125394151096454) (lf 8486529189186280128556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 1071984265803923494) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981531652230) (lf 837769590141796380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13624713357) (lf 900822187169611834) (lf 13624713357) (lf 13624713357)) (node (lf 136355080093896) (lf 8191029983444245594120) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457393) (lf 127557845188696) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 125353654517800) (lf 581639) (lf 581639)) (node (lf 105564995961004) (lf 1008906378532012072) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798002144061571222) (lf 1026930673317609544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956299993) (lf 8191075027137100775446) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805715081) (lf 981890277923356683) (lf 10805715081) (lf 10805715081)) (node (lf 175926222913568) (lf 819749697295401004) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195735) (lf 1130491476527284232) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 122056528871456) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1117012562409111563) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 8043645207327418089526) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062975421309026468) (lf 1130512369932877872) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260753) (lf 108863462883376) (lf 3260753) (lf 3260753))) (node (node (lf 58827831861283) (lf 1008908577555300380) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 8412724206189379584058) (lf 5436465223) (lf 5436465223)) (node (lf 1941733) (lf 8191120055436793167880) (lf 1941733) (lf 1941733)) (node (lf 3539321) (lf 130856380776536) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352267) (lf 981879282806915083) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 963875879145439272) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 1026943867054456916) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056429) (lf 999903580947988502) (lf 2056429) (lf 2056429))) (node (node (lf 1319063) (lf 963880280748900424) (lf 1319063) (lf 1319063)) (node (lf 14161584323) (lf 8412580083304722071596) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1130517865075179532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 855777398694952996) (lf 3211559) (lf 3211559))) (node (node (lf 3422904355) (lf 126450951569419) (lf 3422904355) (lf 3422904355)) (node (lf 114912455614601) (lf 1008906378532257846) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941383) (lf 1949813) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 8191327243009885143088) (lf 3440987) (lf 3440987))) (node (node (lf 24741897609229) (lf 1008916274136809500) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 981890277923520576) (lf 1712209) (lf 1712209)) (node (lf 202317119488048) (lf 7305793433487435923464) (lf 202317119488048) (lf 202317119488048)) (node (lf 3539327) (lf 7969930297422576746566) (lf 3539327) (lf 3539327)))) (node (node (node (lf 647215) (lf 963870384875814966) (lf 647215) (lf 647215)) (node (lf 1414163272302936090) (lf 123151745450024) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12765570287955624935450) (lf 8486511197877514797142) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195139) (lf 91269800181786) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 123154362794068) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369576645) (lf 1035922479140995116) (lf 15369576645) (lf 15369576645)) (node (lf 141302345441489) (lf 1130525562596212762) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 107763280150566) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565667) (lf 123151745089564) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769480) (lf 9150611981338590085174) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500754985) (lf 138004682817606) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 127556503011396) (lf 3457381) (lf 3457381))) (node (node (lf 1062946280693907596) (lf 1117010363385823260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698602707) (lf 8412724209487914467392) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1071984263790657544) (lf 2056419) (lf 2056419)) (node (lf 5637373963) (lf 1071975472529342544) (lf 5637373963) (lf 5637373963))))) (node (node (node (node (lf 1597579) (lf 102263909990440) (lf 1597579) (lf 1597579)) (node (lf 35737416622121) (lf 94563637493800) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441748167) (lf 8486466154184659615816) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 8560181039900245147660) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 1035930178205564986) (lf 3288473613) (lf 3288473613)) (node (lf 106115691372703) (lf 1035953265466703912) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 1026943867457142880) (lf 1843421) (lf 1843421)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 1117010363385823243) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 9150620983040286703660) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 130853024735270) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 111062083518506) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 963870381587218460) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832771213) (lf 1026922976333430842) (lf 14832771213) (lf 14832771213)) (node (lf 1630362445917470794) (lf 7231817306008113594376) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3359091) (lf 15973810280) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 9329000488) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 1116992771199516712) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1117002666804592712) (lf 1777753) (lf 1777753)) (node (lf 140754200477928) (lf 96767089967126) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14027071633) (lf 1026926274868150283) (lf 14027071633) (lf 14027071633)) (node (lf 141300197630113) (lf 837764094328520748) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162911) (lf 16845438984) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375389) (lf 972881983854805024) (lf 3375389) (lf 3375389))) (node (node (lf 10625612834976808796176) (lf 1035951066443415563) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 864791191127326774) (lf 57729259970569) (lf 57729259970569)) (node (lf 13208400238713586335814) (lf 1130525564072607792) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3424597) (lf 127555160834096) (lf 3424597) (lf 3424597))) (node (node (lf 102816082665643) (lf 900825483422728220) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 9150611983537613340730) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 7969786148149640167432) (lf 16040902830) (lf 16040902830)) (node (lf 3391869) (lf 8191246189211708604484) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1400971) (lf 1035922479140667403) (lf 1400971) (lf 1400971)) (node (lf 105015642841239) (lf 1035933474257109032) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 1035953265466703956) (lf 136903762043081) (lf 136903762043081)) (node (lf 1941725) (lf 7969876227838769135638) (lf 1941725) (lf 1941725))) (node (node (lf 14563860617) (lf 1008916277022687304) (lf 14563860617) (lf 14563860617)) (node (lf 15235342531) (lf 900814489111822380) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 16845553686) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326247) (lf 7969786163542802956324) (lf 3326247) (lf 3326247))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 1116992771199762486) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266394278) (lf 138002266832970) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162463) (lf 13154893892) (lf 3162463) (lf 3162463))) (node (node (lf 90673421238059478307651620) (lf 1117002666804314140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448521) (lf 105560230494272) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 8560172030501967134728) (lf 958547) (lf 958547)) (node (lf 94560953008139) (lf 8191327255104513048646) (lf 94560953008139) (lf 94560953008139)))) (node (node (node (lf 1302673) (lf 1008906378532012043) (lf 1302673) (lf 1302673)) (node (lf 102816351084699) (lf 136347495596072) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1026938369899003990) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 108861986488346) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952621706) (lf 126450682986507) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 98530627489893313900199942) (lf 8265105209906579554348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8302034753247350751392) (lf 1130512368859136032) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440955) (lf 118758396592166) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 136347495235612) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 864793388674187322) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500738601) (lf 1130531063778312272) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424615) (lf 118760544075846) (lf 3424615) (lf 3424615))) (node (node (lf 3288719403) (lf 119853881704476) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 8486529200181396406336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 855774098549407756) (lf 1859763) (lf 1859763)) (node (lf 117657073008668) (lf 1071984269159366744) (lf 117657073008668) (lf 117657073008668)))))) (node (node (node (node (node (lf 286725) (lf 126450682527755) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 1117015860944044060) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 1116998268758081600) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 855780695619272716) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 1695883) (lf 1695883)) (node (lf 9224227823600260169882) (lf 117654858416168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 8412724223781565628506) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 999903581216423962) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477261) (lf 136348770959444) (lf 33537319477261) (lf 33537319477261)) (node (lf 118210990497987) (lf 8265123224305089069100) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859683) (lf 1130496976098770982) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7305793449980110340134) (lf 3408193) (lf 3408193))) (node (node (lf 88859811084653856798556166) (lf 94563637493788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 8486367067296275890234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835916005) (lf 8559919828922833928200) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457387) (lf 127556905664586) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 9060384808) (lf 4630585349) (lf 4630585349)) (node (lf 4362477613) (lf 1035922479140667432) (lf 4362477613) (lf 4362477613)) (node (lf 122609976631495) (lf 8486484168583169130568) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 855768601662275606) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 900825487650652224) (lf 3288604689) (lf 3288604689)) (node (lf 864796144299327646) (lf 136347495776296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690001951) (lf 1035953265735155812) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 7969786161343779700768) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 1026940568519524363) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 8412553067204515938358) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474425509) (lf 1130517867088445482) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162443) (lf 7969876238833885413418) (lf 3162443) (lf 3162443))) (node (node (lf 57727112224777) (lf 100062672109596) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280788394124) (lf 8412679170193105797178) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 130855172816966) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152082650513412) (lf 837764098019508268) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466531) (lf 1008908577555300392) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 117654858416212) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 114359276273686) (lf 2056379) (lf 2056379))) (node (node (lf 10256777031044682629126) (lf 1116998269764829248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140750441808032) (lf 837764095804915756) (lf 140750441808032) (lf 140750441808032)) (node (lf 1008928926708908190) (lf 1130525561388253192) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 1071967772726607904) (lf 3178785) (lf 3178785))) (node (node (lf 12953329809) (lf 1117015862219309152) (lf 12953329809) (lf 12953329809)) (node (lf 99135754527527676485877828) (lf 8265042165009354391606) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407277777095) (lf 2056382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424599) (lf 7674737344151785357360) (lf 3424599) (lf 3424599))) (node (node (lf 837765199746654346) (lf 1026926274868150300) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 8043681241621995257920) (lf 13893198023) (lf 13893198023)) (node (lf 7315726417) (lf 111059801817096) (lf 7315726417) (lf 7315726417)) (node (lf 3539325) (lf 8560226106682844512324) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9887652990688889487364) (lf 1116987273641295883) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107989974220161190) (lf 1008916274136809512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950553) (lf 136347495776340) (lf 16711950553) (lf 16711950553)) (node (lf 3129438) (lf 1071971070590451734) (lf 3129438) (lf 3129438))) (node (node (lf 1269787) (lf 109958276907019) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 8486403088396713525292) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490649) (lf 1130496975293464602) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309867) (lf 127554355527716) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 100059182333980) (lf 15235113123) (lf 15235113123)) (node (lf 128107668971721) (lf 8486484158687564480566) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 15973466229) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 14899724382) (lf 3440993) (lf 3440993))) (node (node (lf 97318390292621) (lf 126450682986524) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 963875880487796800) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 1071965572092706824) (lf 811059) (lf 811059)) (node (lf 102263641554972) (lf 1071984267951407174) (lf 102263641554972) (lf 102263641554972))))) (node (node (node (node (lf 286739) (lf 136347495137291) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 126450951569436) (lf 16040452267) (lf 16040452267)) (node (lf 65426915254343) (lf 1026930672914825288) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 118756651761676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 900822189384204346) (lf 1433759) (lf 1433759)) (node (lf 4362575917) (lf 1035947767908483112) (lf 4362575917) (lf 4362575917)) (node (lf 6241869909) (lf 8486529214475047567450) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 8560181047596826542106) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998020239958042) (lf 1008923973604081750) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 127008023044291) (lf 9150566939844758159404) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024035) (lf 16845684774) (lf 6913024035) (lf 6913024035)) (node (lf 3522881) (lf 8560262118987189125158) (lf 3522881) (lf 3522881))) (node (node (lf 819750800901554310) (lf 1035922479140667420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027415693) (lf 8265042167208377647162) (lf 14027415693) (lf 14027415693)) (node (lf 136355080093924) (lf 82472499068936) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375473) (lf 127557308317776) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 123154362794024) (lf 73735) (lf 73735)) (node (lf 91880723694654925561987088) (lf 900819985864507432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804653068439) (lf 1008916274808094792) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583272) (lf 7305631311597431685142) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715085) (lf 105558753935371) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 7896026213243641315372) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 1130480481410842632) (lf 6376054863) (lf 6376054863)) (node (lf 3227927) (lf 108862389141536) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 119853881704459) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 7379562420672666271798) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062977070778040516) (lf 104465416757296) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178833) (lf 1071975469979205674) (lf 3178833) (lf 3178833))) (node (node (lf 1400875) (lf 102260219002908) (lf 1400875) (lf 1400875)) (node (lf 1062970472298741900) (lf 8486484160886587736122) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 893029) (lf 8191102041038283653128) (lf 893029) (lf 893029)) (node (lf 3449251) (lf 1044949475510779984) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 94567328809004) (lf 1138699) (lf 1138699)) (node (lf 1466533) (lf 1116994970222805032) (lf 1466533) (lf 1466533)) (node (lf 66526426865737) (lf 1035947767908483156) (lf 66526426865737) (lf 66526426865737)) (node (lf 761917) (lf 15973138454) (lf 761917) (lf 761917))) (node (node (lf 14429708439) (lf 109960491597896) (lf 14429708439) (lf 14429708439)) (node (lf 5033746499) (lf 7896071249239915102252) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 1130500272888872972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 1071978767843049504) (lf 3326241) (lf 3326241))) (node (node (lf 1335331) (lf 125353654567012) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 9150485880549023481910) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608413863) (lf 16846094424) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342681) (lf 7969930285327948841008) (lf 3342681) (lf 3342681))) (node (node (lf 33538393350187) (lf 109956800512028) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714439) (lf 900825485704495168) (lf 16040714439) (lf 16040714439)) (node (lf 202317388120144) (lf 127552476479496) (lf 202317388120144) (lf 202317388120144)) (node (lf 3441023) (lf 1071975471724036164) (lf 3441023) (lf 3441023)))) (node (node (node (lf 385041) (lf 900819990092513334) (lf 385041) (lf 385041)) (node (lf 1531963) (lf 1117002666804314152) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 981902373625217110) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889002688) (lf 1071984264730181654) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738740763) (lf 117656804573268) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490495683) (lf 981879282807242796) (lf 13490495683) (lf 13490495683)) (node (lf 141302345490593) (lf 1130514567479771162) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522861) (lf 7969786164642314584102) (lf 3522861) (lf 3522861))) (node (node (lf 10773096719422698307588) (lf 5637472284) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7969930299079227113608) (lf 1008906379203444790) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121032807) (lf 1130522267014070342) (lf 8121032807) (lf 8121032807)) (node (lf 3375461) (lf 114362363281476) (lf 3375461) (lf 3375461))) (node (node (lf 130304007577765) (lf 1026938369496236060) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 8486484164185122619456) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 8560262102494514708488) (lf 2023651) (lf 2023651)) (node (lf 109960223064092) (lf 1071975472126689354) (lf 109960223064092) (lf 109960223064092))))) (node (node (node (node (lf 1335431) (lf 94567328481320) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 837764092583575592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 8043744296414825070664) (lf 65426780905495) (lf 65426780905495)) (node (lf 974903) (lf 130854635536396) (lf 974903) (lf 974903))) (node (node (lf 1187857) (lf 1008908580441292858) (lf 1187857) (lf 1187857)) (node (lf 106115691405487) (lf 1035951066443415592) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820701) (lf 9150621008329054142554) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1071975468905463834) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1035945571368353878) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 1026915280154820652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 96768432144426) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 864791188308672540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771269) (lf 9150485882748046737466) (lf 14832771269) (lf 14832771269)) (node (lf 136355080077512) (lf 6125012661583527231496) (lf 136355080077512) (lf 136355080077512)) (node (lf 3482023) (lf 15973679192) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 126453166161960) (lf 1122439) (lf 1122439)) (node (lf 97318457409680) (lf 1026920777309929512) (lf 97318457409680) (lf 97318457409680)) (node (lf 9076770979996205891734) (lf 9150611991234194735176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 1071944682310991894) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456905) (lf 1008911878707740736) (lf 11879456905) (lf 11879456905)) (node (lf 1441187618913386528) (lf 9150404810258172526636) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025195727) (lf 1130494775062216712) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 127554087092256) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 1117012563684425818) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070777794724) (lf 1130514568956166192) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342673) (lf 114361021104176) (lf 3342673) (lf 3342673))) (node (node (lf 90067113590792198824411146) (lf 1035930175722176540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 8486511182484352008250) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 8560054936911655288840) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 130857454518376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 981879286095626284) (lf 614411) (lf 614411)) (node (lf 1396180759362289702) (lf 981890277923356712) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123709622509769) (lf 1035951066443415636) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056413) (lf 1044939577221775382) (lf 2056413) (lf 2056413))) (node (node (lf 1237129) (lf 981894679258415176) (lf 1237129) (lf 1237129)) (node (lf 15235326147) (lf 8486367059599694495788) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 1130488178931875862) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 96768029491236) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 126453166194790) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906183) (lf 1026920777310175286) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143297191) (lf 2056430) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 8560262124484747264048) (lf 3473755) (lf 3473755))) (node (node (lf 33538124898317) (lf 1026930672914726940) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223439) (lf 1008911876090396736) (lf 6510223439) (lf 6510223439)) (node (lf 1657384043480219696) (lf 7674728314962298044424) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 105562176487435) (lf 8191291226307494019142) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 81605370723245044590002182) (lf 963870385144250422) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911276715) (lf 125351037141032) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765561280206010400794) (lf 1008923971389489238) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3252619) (lf 93468823470106) (lf 3252619) (lf 3252619))) (node (node (lf 102265185853578) (lf 123154631229524) (lf 102265185853578) (lf 102265185853578)) (node (lf 125357748953282) (lf 94565114216492) (lf 125357748953282) (lf 125357748953282)) (node (lf 123709622460577) (lf 138004682457114) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522871) (lf 108862791794726) (lf 3522871) (lf 3522871))) (node (node (lf 15369281699) (lf 125351036780572) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 9150620988537844842550) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 1130517869235929162) (lf 8121032805) (lf 8121032805)) (node (lf 3506533) (lf 15973515332) (lf 3506533) (lf 3506533))) (node (node (lf 1062944631225090188) (lf 1008926169741606940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 8486511185782886891584) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1071939184081682444) (lf 2056403) (lf 2056403)) (node (lf 9328820252) (lf 1071984268622495824) (lf 9328820252) (lf 9328820252))))) (node (node (node (node (lf 1597603) (lf 105562176487464) (lf 1597603) (lf 1597603)) (node (lf 3288719401) (lf 963864884028997672) (lf 3288719401) (lf 3288719401)) (node (lf 122610110881991) (lf 963880278534307912) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 1071965572361142284) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 102261695397899) (lf 5435957261) (lf 5435957261)) (node (lf 105015911309487) (lf 125351439925288) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1071950180540301344) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1117010364661170262) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1116987273641803820) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280644) (lf 1130500274902138922) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 118758665027626) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 981884780365135900) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513037) (lf 1035930175722389562) (lf 15906513037) (lf 15906513037)) (node (lf 1630362445917470762) (lf 1071941382836535304) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3391859) (lf 891820491110137924) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 136348502523944) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 864793387331960872) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 981902372551442516) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200477912) (lf 1071953478404145174) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14027202705) (lf 1026926277485690944) (lf 14027202705) (lf 14027202705)) (node (lf 106115624206496) (lf 7896044227642150830124) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245099679) (lf 1130512367248523272) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391773) (lf 999903581619077152) (lf 3391773) (lf 3391773))) (node (node (lf 10625756950164884652048) (lf 123152416636939) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333810761) (lf 9150449851752004452406) (lf 57730333810761) (lf 57730333810761)) (node (lf 13208400238713586335782) (lf 1044931878425788464) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3473749) (lf 15973351472) (lf 3473749) (lf 3473749))) (node (node (lf 102815948431523) (lf 105558753935388) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 9150620990736868098106) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 8560081958509419560968) (lf 131407076245678) (lf 131407076245678)) (node (lf 3416479) (lf 8560181070686570725444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 1035922481624170540) (lf 1663115) (lf 1663115)) (node (lf 105015642742935) (lf 105560230330408) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 125351439925332) (lf 14564384969) (lf 14564384969)) (node (lf 140754267504860) (lf 1071964473520586774) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1319049) (lf 1026930675263766600) (lf 1319049) (lf 1319049)) (node (lf 14161633475) (lf 7896107278036934131756) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 138001461198870) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424553) (lf 12752027684) (lf 3424553) (lf 3424553))) (node (node (lf 11476983971) (lf 136347495776263) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 8265105215404137693238) (lf 114912455598217) (lf 114912455598217)) (node (lf 8781695141208057757862) (lf 138002669486160) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244383) (lf 13289111622) (lf 3244383) (lf 3244383))) (node (node (lf 90673421184014633310388236) (lf 117653516222492) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101206735) (lf 1116998268757901376) (lf 15101206735) (lf 15101206735)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947)) (node (lf 94567328481308) (lf 8560262136579375169606) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 1433745) (lf 1008906381418037302) (lf 1433745) (lf 1433745)) (node (lf 1126004372998078634) (lf 981902372551442472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 120410684874907) (lf 9150611998930776129622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 114359544709146) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 7114227723) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 8412679162496524402732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005191840) (lf 1130517866417356832) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473723) (lf 122056931524646) (lf 3473723) (lf 3473723))) (node (node (lf 30239724216359) (lf 819749693805658140) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198019) (lf 7896071256936496496698) (lf 13893198019) (lf 13893198019)) (node (lf 57731139051561) (lf 138004682899536) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457383) (lf 122059079008326) (lf 3457383) (lf 3457383))) (node (node (lf 3288719399) (lf 1117012562409111580) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262711230546) (lf 1026926275271098432) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1728691) (lf 91268860657676) (lf 1728691) (lf 1728691)) (lf 119852807454731))))))
set_option maxRecDepth 524288 in
private def p33455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448e11582b08f5b1ebc3d64ceb8d4e01da3a4c7490ed61f4a39dc7bf0e7533a667590d319d133ae66e8ceaa243185485ac4a50cc935de02d86471aed40b609782ac9aef071c047900e8ad715ac80d4cf1942e0b1a66ec05b0c8a191c07d4afd847e09ca50bc0af21d908a610a8117878a170206dc0db1aad03be03e80b52169036e10c85f90bda194c3238215022e0ab415482c7045209ac0778d0f033e036c65e4813a05a32ca077d0c5022e08543238229201e43bc87e82a9055e191450b8a21102617041d883cb078a0f4407786f1015635ec6bb846f19e103be07784ad19e908a63238215022e0ab412f85bd0aae1524883822919ba441c6a885f70bda10ec329863d0c8a17041e28afd161e12a45824afd9aa2160c32b86531ae635f48598415087a133c27d8afca20f0f442e042298c8a28842f685f70876448450f4117842a431410c86450bda194c32385f70122045c0978133026e04a42e290ef058e441c2ab82a50876094c8918d491aa208a451084a9143d08a61de821d04523374674841501824462891c64515a22b3c890c4a91aa1447e1e28094a1fb07f40ff8d06a1cf00c46948d2321fa048c87346e3815a43b20dcc1b900ee436c37150e580ba083432381c70392072c0a790e4a1e343c4861511d8f4e1b5a88dc6cb0d1b1e9c3465119806201dc87a80ca8df31f2c37c511781220ab265ac0a7014632d288ac6470bf217b4094826b05591a5e3dc8696a03b19943e4c651203a1f22889c76f0d0f1a1c3e48664a20740243b7479d8a4217ac3ce876ea1e71ee437150f1a1e61b5a369c3cd220519f634f87b70d2919ee39180770cfa1aa2339c6d30db619cc33d86890e4243c233bc67722231a8c03b510f80ee1a7c35186730cee1a2438e90f1a1e20112886c7a70e39442e1e484caa213054c0c351078ca6191c2fc85ed04d60b1c1525105859e105418251038c8a43fa880c0330c8e0614861814f1a3e08340e450ff885a132a87ec0c121a6339a87dc0c10cf143e60208005018919e633c8076a1ef1e9c35750f58d5e43ce3d386a28cf319e43524ce5823e048467250f180120bfa877c05300aa339a876c05900d943ae3db86aaa1d301046bcc0771af21a22873c41501951ae63c686b88cf319e435880c4a1cb07fc019864700ee1bc435182af0cee0a9436b82530309433e86786d2a0e3047c062422f845e41c40c250e38caa191c0fa81f900ba0834870c1590391437e3db8718a1bb0ed401a812100ee1a7c35186730cee1cbc38e83db09420bf286dc7b90d4143660948647040e0ae415450b58ca6191c85a50d79af21b1a86ac2ad040e0b1a860c5f90bda00e401d826b2181434e097900ea1a3031402086ab219f1edc344479d8f961e72862c64700ba4312866c67b0db5432e3e690c98f7e1e0a863c6db00ee19ec35350c5841a071a861c15303091bc611780770de235e63db869e9aeb35d483c8d78a183191c044808b055942fe03e807f055942f601d82112177055c0c750b9807608440ab8190a16f1f443cac5d10d031a043ca50b580fe02dc16382a8a167182c331900b0c59403e323864501fb016c07e42a78c16403a152c2a7011e0a9237bc09105511a1634286f6a16305840b18600a15f162c31d46838d061eca856c0d104d542ae3058664a12b186417d841889b7194426d90950f7942a6311863ea14f188c3a850a58e1a0aca851c64f056542860688436a13f4164010509d82b205ea84dc6170cc91bce3e586f2a133024c2645097826e0aaa84ac7bf0ec9424e04982aa8c63180c31850918936197a847c62108c21d46335863e8e7b1ebc39e467f8f961d4212cc67f0dea0962846c7390e8b1f2c3a2508b82ce083c0e2508984160712843c6610b9e42163e487cb0f1d420e3d687af0ecd4206303844107de0ff283fc15b02b20a1283ec281050a41ee02e8159041a071283cc05f078e0b641c35075a0ea37ac1948de0a0ef19a43215075a0da37b41968ddea0e719a42cb50718da61edc37842858c8e0a12837c07d0102131a836c33f064e3792835c03d062a189418950698012001400083b5064e104417e80c720cf1c7c832c78d0d61418e01e83c720c30c542a1c5430a96180282fc24504a14176043808d0041416e32887730f5e1f0282cc15b02ba1802219c625086600f41e38314a0af00f41e38312a0ab1884260505387a20252828c49d0755413e3358642a09b187c320475d8f6e1d72825c49d075d412603d80890299411e01b8369009941162dc865ea0870f0c1f55041811e053281fc5970b22187c31f86530c0140f601b80b7009940ee01b8365009940e63db872ea06f05cc01050358412170a21cc4390be210ca819c6530cae1412818c4f909e6197a817c4eb09c2197a816ccc108de331a262c3c1007a0d2416883148983131404884c0a04f0f04813502b806e02e41af804ca05304ac27683c3098d409e1aa83eaa04b0fdc2ff902104a1408e32882b10f7a1efc383502182ee008280fc6510ea240763e587baa037180c317852120331eac3b8c7bf0ee1405e2dc9015893a197a809c5ff0be204b40978268a023123423943e187c20fa404a500f8c5e4036331900b8f5240263e587c8a00f19a4233863ea00b17ec2f885610ab6084c0c750038c06184431850018b62089c2eb4fff830206aa316c6030c59) (ReplayFast.packedGroup 6 0x94c0e386731a51071e04980870c8e07240e3814f039608ba33bc3d101261b94029915f005e191c68282ad04a619dc68d8d3d033e07fc03b90f10de119de3728677035e333487e82011a15333604983cb1a961c66029802f00ee1a8c3d3871d199919de32380931a0a0f2c043832b0dca014c0178677039205643788cf903fe345c6808025034a011434487b70e32333267cc0930dca00bc6858d371a060b3c012819b008a1a243db871905fa10542058cdb01b234ea378c093010e191c195915f05520abc33b81c703960f2c01780770d461e9c38e86d719f216f43788539033e34cc68b4cf9a2be024c32382ad04a6021c6858d030336440233bcd1f1a0e07fc0cf867719f13416049808706561b94029802f0c8e35ec69081c902b234446988d0503fe067c01290dc9af70f2c04986e500a600bc6a6c6b31a9a01da6b4c3c5079e35b2369c3d1078a35ea350c0770da61a826a4c05900be0eaa670c3cf1a91032e17e8011059e032c6704d618242358a6a6c67719ab1a8c3d3871d1a663572372c6e507624622372c6e519aa081c8ae42a78c060a9a372cd57078a35341e78d4919aa0f2c10386771a960b3c699806100a61b9266ad18919aa357c1e28d5699ff1c6c394c7b90e5133ee02e82030129335666a91791ad133e601780770d3e1edc3448045000e431a66accd51ab60f3c6ab4cd5a312355c04983b500c2014c1e58d5d059e1b94666c6771a651b9638d86d38f721ca41bd4379805e462a030d15f00c20de404b80a101460264052902919f2333410390d900b233fc1e190c086f301841bc86d30422441c6ab46d386f233ec66a8d5b0d2235a21bcccd51aae45cc0308cd50c8a457c26584c71ac245e467d84cd080e014c6888d5b1a6240a483c86d322da43f408c8d5d19be348487a83790182054c8b386ab0d621edc3c686c70dca04fc07681ba9ac333548c98d611aad43d667d80610c8a457c66a84cb080e014c0178d5b0da6337c060811f1af301dc87a80c69ac333548cd8cd522f233ec32291731ab6358483c83b31ab9358667d80610c8a457c66a84cb00a600bc6888d5b1a62067c369841f19be358408f83411af133ee66a919319f5462e021800905f933ee67d8d56a05319148ca4cfba3221914030915f19aa131c8cc8cd5231646448cd919707720184322915f098e19542e08215041e357c6988d5d1a420e3c8148cd103ea33ec1f180ff03a226128cdc1fb0b81465e8c880610c8a457c66a84c7232e466619791731abe13946b05197a322462c030864522be3354265840700a600bc8cb80770d3e1a8c3db87a70d121c7417e82c900120b3c8c380451a6e067c68b519780c2191408c85c1042a46566af902919f5464666a9191232746046ab5191a3161914030915f19aa132c2038d57231f0cac1da802f0b8207ec10a820f1a4234446988153033e463c17e82c9059e461c6ae518f8e421d8c36d8d13030d463612f82aca31733548c4d1791aad461e322838780be0e1a860d0c10129461639783da99ab01841e88d56999b191466a9029199933e63228cf9205234e28c1cd752303084c2e04d6b865e0c946b5517f866e0f6a348c2130d2145f688d81409a8300bc29c90c7033e068c6a047838f061efc8bdc7cd0cc145e610485c0a2ef195c3228653079a132c2638095083e02fc05d8504a2d7020411c406180c2355a8b4c02300cd34ce1d9802f059e34ca8abc02f1a670cac17f406180c23542339d0c30ce619de29c85bc80c3014c322812108de45dc042809303f608241098215041e018469091691aba34c41c4838701460b2433b8d138a7216ea33bc02f077a19dc6894ccf814602646674d13805e1c7436b82ff064a344c6998153033e061a86ed16b00ed018602986570c8a19548bc805f07960e1c16482d3075e01848bb81fb042a455c86e9168a2f311bc6a5517788de352c8bac3cb0b8145ce10a85c0a2e3191c02e820f0392007c32283cb070d45be1e2916d841e170286ec0a5065643728b5c6a30d1a01128abcd631abe334423791568d531aa403b4d758c8a35d28b4c6451ab6358c83c846f1ab9459e01780c6a2cb105467051638d1a1cca887c1a9066200bc8875161882a44628afc091011e45762e08d56a2b7453469051598d3e01da8abc38f1ab945563598d209a8335042a38d34a2a719141dd83bd1aba41e46ad50c7a18e061a8a8c091011e17023cfc7bf0f3e17aa87cc02f033600940204d799af20122007c0a1033e07fc00750d18a721712359c1fd1a611a462ab85c4830b00bc013833d0085003e01786910ec61b6c0c2800f000e4342348c02f0d221acc87c50d780ee435c0a050e180fa023c11c50db802601dc86d86748dcf1d8c3734d038c8e340c68f805d21c11c5e3d387168e471c0c391467d8cfa01da8a7c6a100ed40e603b83db20721a7a8a6c05d2269452e89b82b6a293446c09e51478d1a1a628a2c48d07e6128423950bb807642ea8a1c207055106de02a81b6a24f180c893514185120ac289ac647226944fe3e686fb8f7e1bea89ec211055144ee39b87030d3901b602c80b103da01b289cc14b0a0944de3d68708a26b057c10581c8a26708140c751318c5e44be32887ab0f7e1ef2896c0d5058544ae185843a8d071a0c3a050bb840a42ea894d08309b1449e305862ea24b1f343a9c7bf0ea5)) (q (ReplayFast.packedGroup 6 0x94c13782af054517ae12b86850bd5337e16882f699b7194466cc70f05650b5e16b82d50c013356090872684db0854155426584ca17cc136422f80a208ba668c033218d204e01e9060886710cc21a47cb85b2418a3e3c0a522fd1f1601e91768f870ecc8c147bf877644123dec56720e91ee6323907c8cef00f433b47b78236459a007c11b001d1ebe1da91568f2f01448b4478d80c2204a3c3c34120d901160178044808300bc0204047805e011a021c02f0085012601780488a47181429140f180a603c2033c05100cd03ce02980f2860300d418042ff806a0bfa031c05100c50df602b837c85fb00d417e4305806a0c12181c035060506260198188830f00cc0c340c78062031a064c0310191031601880c486f7015c1bd406580a20192034c05100d110063038400880b181c20244038c0e100a1ffc60707fd06ee02a81ba8c5f180c31746338c0618ca1fec60707f9149630285248a3f181428f45218c0a14823bec7af0ef91d1e3d787468deb1ebc37a46df8f5e1b7a3b9c7af0ee51dae3df87bc8dd71efc37546bf8f7e1afa393c7b722b119c63db86708e231edc393470f8e221c3a380c7110e011bbe38886ee8dc31c4437046c58e221b123b4c76b0ed11d663b587588e831dac3a046c38ed61b0a3c0c7970f0d1dfe3cb877e8eeb1e5c3ba477b8f961e023a7c7cb0ef51c0e381874e8e6f1c0c39b47618f1a1d823a6c78d0e991b363c686cc80271ee400947158f721c52368c7b90da119463e386508f831f1432847bd8f7a19423ddc7bb0ca11e963e186508f471f0432845eb8f4a17aa3d0c7a30bd519d63d085ea802719d400946718ce2004a38ec0a1005e1c72667c0c1006241c2666c03b2265332e02e908a999301748444cc78172409a0c7c03b031d065e01d8196832700ec0c94191807606420cac03b0329072602e81c8838701740e141c580ba0712140c6470501120e3228482890b191424244878c8a121a240c64509010c5601e831481a700e406942878c8e0a1a141c647050509fe323827e81f3016c07c40f780b603da07dc05b01f512263228488862f00f418b4319807a0c62189c03d0625331616c9056998702e48234cc180c2332a65fc061198d32f60308cc4997701846614cb980c2330265bc061197d32ce0308cba9963018465c4caf80c232da637c06119612e8e0308cae8f4f0184659476380c23322396c5b50cbd1c768a480408ddb1e5c3764719873e40c2378c66d20291b962dc81f28db71174310863a8db319b480b46d78b720e9218dc03d06351b4e26384c907ea121a35bc65b05811ace3598d47040e191c156809122b91ace35385ed0bf21ac606b826a8d5f1c0c39646ab8f6e1ada353c06119791a9626a83da824f049c04a46a3840a15242de469f82ae05ea348c30b086d013601b804c80ef1a9403b467d88ca141233bc0bf07820252339c0bf07860252117c67d00cd071e1048238819713a421b406180c233a2039d0df0d1101868af8061012e028c05280730dca333c69c80591aae08541e290c080e7355c03080a300e60f148bc8d3080e701840528d5e80c3355c030822f076245ca030cd57045e0ec40308691042645d46ad83b91ab9018633b81c70ce608bc03980750762457c017864500c2454c6888d631ab6067c265842d080e337c06091670d561ac43db878d0d121b640209109004e14e435940618cee08bc1d880cb00c2457c32283b9077a358c6ae84c720520e3c1c484e507c633446b580ff13a519ce34f8d56845f355c35182150196457c32382ad0ce608bc0fe86a7022e094c0298d1904be46046718d690da6030408f91608d4f19cc11781fd22be1a8c3238215055a094c0658053005e067c86186db0ec61a9c03b81210da61702117c67301961a8c10a822922be191c156825305520abc0178d2700ba44d486281c91a32072c0a7819f03fe08ba351cd5701961abc02986730dca1a8c8a691550426357c1e285c50d2214e42a48d5b221e3592359c4c51ab11a8e6ab80cb0d461abe08c90291ac11a8e34f86770dca1acc3398053005e01dc68886a30f4e1b5c1e2802f033e344c884469f8cee45bc69046778196357a339c6e51a59032e32280cb07620ed41d98d7522e619cc83c8d5c8ce70ed46ad40cb9aae032c339867719c2460233bc6e50cee45cc8af8647042a0ab41298053005e0f441e78d151ae2067c0ff812121ca01dc8788d228cef34d41e791728ce7032c33b8673230119de065915f0c8a19cc33b811f1ac2356c87f8cde8cef032c0e386730dca014c688916d03fe34840a98d410b7519ce1e78d5a8197355c06591730dca032c8c0915f0c8a19cc6b084cb080e463a339c32b0dca014c01786730d6601dc34f87b70d12071c688819f009119ce0e3867303fe3442339c0cb00a600bc03b8d2122e2083c8688cd4838f1b9469840cb9aae071c049915f0c8e0f440658d61231a3392065c3cb07a2071c8a6809306560be4372806122be00bc32285ed0c8e17dc33982ad04a6097c21d8677019607f43788c6f03662e8a065c32b00a600bc03b86a30f4e1c7435780cb1aa21c648b246f19a7a105466d467785f234a46928cd9059e439c20a86b50e460bf2339c3cb01261b94029802f1a9a456c0e3cd5701260cac372915f005e191c1e8867700e204846b08d1b1a7a0aa4156819f055e) (ReplayFast.packedGroup 6 0x3c4c0bc8a2b0c3e05cc0c986210a822e940a588c2945719345158b2722c715b45254f138cd62b0c5d4c14b13130b0c1638207055a1d3e03e82368a830fbc0b5864f0c9a05cc0bc81931186052c5238bb5030215b428485210ede1ddc804874f0e8219942a0840b07fd230e33582c3058e081c1568091026e04cc68288c3148e0604781479d8cd617cc128816b0cea188c310861f0c9e1934304879d05860b1c10382ad012204dc09988c312b60a2c4c48ba913c626844c683ef047e05e44ba8a010c9315cc3244ba9958a266c252896f217a34140c08f12931305ac4ce898902f225c44f78573170f06042848521165314fc3a7876e958b193c47e495b936226bc47e89b49187119c83b88c309f923f61f788fc8f3b19d4310864f0272052c0a1814701c2415c2b3879d136226bc4ad89b48f3b17cc128816b0c421934145879d13be261c4f18179224227943e685090ee214823cec28b0be609440b586230c421934304879d131205e44f78a4b8a1214844dbc76f11034024331479d8f3a22044d0479d87de0a2c0b5823f110219244c681791401192632686490a121e72440c64f12b519d631186210c3e193c30485f311020a24146828b04a226944c789c913e2279c11f866b07de19d409c814b1406256e21f84a5224213644aac7690fa519d60bc8a0912f2193432482c7043215ec507850b0cea174247ec43f2242226e1ff873d0f9d220630f8b9f110218845d483ef0c462ca432783ff0e72402484d8621175217b42f8849f095212945d78bb70932120c24086690cbe411c1c68500910326dc44d8bbf0c422ea4311843d05222e1c335864311022edc5cf814b08820b0c1638b93040e0ab409b81330a06230e66180e4913717cc3158b9f089a2edc4db829105262e1c562814b0cda0944163817900da292c2c785831c26041c75b488191022efc2268b9e910318845d4843f173d2176335865e900f0fd4241410d80a2014c42e895b100e23f44aa878b0f021b143e8916305220a34461889b0cd6043409c82c3052a22048c4c6170cc5458e4aa87890d8623f48b15183841a0aaa13ac28904e945fe1e885c2a2f30b6418a51778a3e45be3b98784a2db1e9434085d6a2d317f429a51678e821f028b2c6690cbd255602b80550b422552863c5ab218d44de39d87710a3e17941fe45a18b52168289ac0d10c5210ea87ec62904d124ae3d287810b451ba63bd86e890bb217447ec8fd092e201a42ec05300a22174326892b226d24f631480d104d124ae35e805322ca24ac02b916690bb44d449e885d22da201c148828d1186226c4a4c66d0c8e405242ed165125644d449e860300a6015c4a4885d21fa1eec8b3c67f218223f24a4c65d0cb2182c029805700aa16dc4aa89490b4215dc3c2878921921eb43ac879108ea127c8b45165a2ce459489a893d093219148b6865f0cda230c1488806a2db180c3e086c322c5459e8b2860300ae01548b687bb0ef6459a8b6c65922ca44d449e84990c16015c02a89550b421e143c090c90f5a1f443c88661093e45a42bb89490b6e43f442e51698b9e18b41ea843d09f5459e2d08954a2cb16a44aa513591fa113402b8055226a1eac35f873b21920ffc2f291630c9a168c4aa516380a6014489b5135a26a23f28b0c73b094a457e3b284d6a2bb420c318515b8a2a00828acc4a308e9455e39e83fea2ab182c31891538c16452634387a8a26f044c4035135889a44ce3058630a233083415447678eca1d9c39d910f8f5a0ffc2f08630a213145428980208223125408851058ef61eea860c48f21814406307863121ff44dc15950fd8526201a87ac22703c143c62d3865ea1cf1b1432850e5a25e18b286ec24504fd43460ac81c4a18f015c02a90c68223014c028829102760442867c7ad0c61431e28585a2a18719b432f50c187e211da816c20d04f640b2845c059015e0252699c49b090d04f6168834b0625018e09e8d3300c53a1e743811f21153a1e71381231d0d352e05e8d4aa117048472a50898d2e1c6a813c09d204d41f6013832505fe41d603980429e873d147a4833b1e853d16192832f1e8941c609680f6a0db16e41d6447b88f603e2281c46509fb140c32d84fca0c7018c699813ea0c3091407b5057a09e41dc0a6503b816e40ea829c3f5093212d42405047824a03da690c2d1085a3482814c09f204f00ac033436b86d601326bdc4f50cbd35d609b84c88aa315442aa86009ae311b42654d6b85ba0b6c3004d69866214ec02390cf030d35961e083149ac70fc42384d61848609426afc0bf047135761a683149ab70edc3934d59807204cc04a4d5180460cdc68d4d4d841208da093c039024d346e68d80429a9713b40a64d41855634f612482849a770a6404a4673840e04dc3394d39826e349269bc2cb05f919d634086749a6b04fc0328d338d2e1b22698c2d705ed34a61e88d049a4f098c12e86009a4b08548294d23a2c60f6a690c3cd0625347e29386009a371a2c34b80649a33008c0204d1785ee16d48284d1587820c4a689c4d5027d344603f807d0551342e37c87ba9a0f41640bd4d05842a170a681c24505093406129911899f31a340224ce585960bfa38cc7190299338e2d7876a99c30854154468585a20d3417b4523a0b6148a151c52d05ed03c606081190d321a5434d90f70d561b3406280f1027a))) (q (q (ReplayFast.packedGroup 6 0x22142cc885b0c7a222c44e8847010e021403c881d046e08940c085bf1de1222e44b8847010e021403c801b0b16161c40e888f046e0fac44c817b044a05b41ec8eda90b7021c04286210c3e211482a8893111617147cd45998cd6216a274c4e90cda1664233863f010e0214041861f120f17141568f6a907b017c02c801d1a2e0e9a3fec5b505ed16662cc8087010a020c02e8869055a17044d5896289d316643fe8869128e13a441e890692031624297483d92c6124c303883c90ef14c42fe825090e705b429247fd90ee21cc84787fc90e739dc43b8873211e021c041805b1216130c48048738cd6423c4394e7780be016c24f8e770936121273bc8771e3a423c73b4f1da11e242a73bc4a3121d249622e91c090ef101c0438085010621dc26182ad11163d9a480c0ed1d01222e25284a912492216042887f8036063a43bc4070cd621ce422863d0c7e126c02f805910e60d9c1b083a690e7021c03c805f00b2007443982f707d60e9a439c08700f2017c02c85b5239d2116043808300be016c2f884c9091113a62cc888b108a13a443f8873211e21dc8e8828b092621e630387c110a71d0451547e587de0ffa274c599111613a43f280ed10a62112431c459238113a63358087010a020c02f805b10f212648298485090e0ab42f8863f09d20b0a429c05d00b639dc0d888848fbf052c16345998b32021404187df055a021c042805d10a51f7e3ef89410cda216e0428083055a215e0a582c290a717044d5481b8bca100a405c5fd02f609423fbc74107f91f7e2cc87df0fca1fdc249823f0c06476c40548058aee20123efc7df10e61f7c40d8598907b08fc8ed481b8c221254266828b0c06206c3b587ab0c62470c11f849523b5206e2d689008fbf166422684950516180c3ef883d1036017444281b10b063c8241ec28b0c06159c41e91d1109f1dac3d58632907b0a2c301881ba0061eac8eb876a8fbf1254226828b0c061f7c3b587ab2006206a3efc5ad107916668f885991089166e07682728b33213c3ef8497051a08fc308859910b619b442d8497051a1844301849d21e247f43b580ed0f564764318844310a51666301805f00ba113431887ab0ed6215c3cf88630b32166c78e485780be016c1f683f11a66215a8fec60323ab475432851fb8ece13628efc05900ba16dc8ef51f9a3de20728fbc65d03e922862d688a0a3eb433c3d14e0783aa07347034ed9810e020c02f805b239213242424dfd9bfa074476c512f8c0644ba8f9c50b0a4147c60428083055a351a897d12f23df160c317510f8926180c22687c10f461d0488751ed87e20ffa8f5c57b108547a61fa8d32a3cf03b473d46ff8f021bfa3cac7950f4947963d287750a3d478e3c0859ea3c307d404280790471477e0bc81f6a20b44142cf51dd8f92198a8edc28b235d476602f885720a6216a8ebc5a90b62218a896c65b2259253e2d785a9129d46ee8dd8e7a84b309643e751d58e022bf28e9d03d058d47360418085055a4732685c0ed1a1609ca8e8c5ad1109473e1f583aaa39b021c04285c11ed5472e2518472a393017c02d91c787ea121a8e2c0230086451c3cb51c3920211344a046838d060ffa8e0c6210c7d46fe0428079046d46f634087a4a2af455c3d15167a2ce0ff2872c60321c946ee70480ff1d5546e6105815f032146de10291aca36b177c2f28418a36716b48d8c76b0f9a468a8d7c5ad03621eec37c827082cf05940b3860099d701540fe8ceaa35b055c0c844e989d213226aec2d11ab946ae0608b7ca353015c1dd8726a34f06a47804ec5a34e133c26a8ec4a34f3f2c2698ec2a34b04bc13d80f6a347184c33151a1817604ac04a519f9ee20cdc7c5519d879e0c628cdc5af1e2540662bb8525203218ba8ccc28f056510ae1fb842b05ba18028cbc307004145e601c9178a32b2e9c04a805b0509464e1478227204546462e8918f8d021ec283ad07505f946368928472a31711543818692a2f300f421c516388de0dea792c207055535e63b487c0974f01741068094973b08440c74b8784f20a925c2c0130d152df60188d78957f145c55cc6270c01292e040807f0b81290e040804c947f04b406949c7883e0f3418c49af878e45e211dc7590fa61d5c3c0859d0bbe198211ac23b00fe08d24d5c1b11e49260e14a824904fd26068a4900292d3081c156495b8ae61742461c6870e711e7623390768ceb127427f4649a16e198a2a0c6750c46188430f86090be609440b585410f3a0a24146828b137e265c4e08983047e0fbc0bc896b0c92271a3cec2a50f3a230c4d58995051e26040b989690326060477948c382d61934148829316422e0c55c846720ee05e42b38a3f170e2e123cec79d0c9e13344ad829116fe193c515873920121294148909b16411e764d7829116f915062f982510cea1884327879d05260a342a088c3148623f455f4a438c4219d42f982510cd61e74149828d0a82230c0b5864f02f2290c1638143028e038482b856711fa1884326860914962e9a521c64d04322b145218ba70ada2e74789c5090a412e763268b998ee22c9e3c885d094570fbc21f83fe918705ac3268b99157a05e45208b9d0ada1424290876f201244822a0c79d051a0a4c2f9825102d619d4311864d0c123c4c0bc85411482458c5ce45418c12188c33a85f304a205ac3ce828d0526) (ReplayFast.packedGroup 6 0x49047b747fd80321ff2770c03d1efe0c741958f8d09e213d47b980610e5b006439682f68ac7158c21e8ee11fc609544a18ee90ace42ca774cee904aa250c01b85811b9d3ba618e808d00f60cac1988ee907d63e3a774c32b063a023403d803b1dd20a8c1f5882f1df6066c7714ee986560c74046807b007a0fac90b4e4ba29218b22b1cee11fc609544a1831d011a01ec01b88f5089e158c7258dd9063e0fac6f54e4b9fc609544a188f5089e00dc2b1831d007a0b9490287bd0c661eac3d4873b2012392c20045639fc609544a188f5089e3b8418e808d00f60cac198920b0ac6023403d803b05460fac785924d1dd1482e192832b063a023403d83eb1f893b86905831d007a00dc6e292411dc1494e01e80371b89482e7f19253063a00f401d80371b8a3bdc1a18f810546482c4175253811a01ec18e83eb24a300f47bd524fa49e0d041a18fdea49f3f541a28fd8a49b066c417524b8e3e443483291110016031a7f1c4cd1fc549261918dd6a473142c2d585209fc73f8c18e808d00f60fac91c52478a2214c2921c5fb0bde10da91ec80d0276231a91cc03707b23722913c5970b2a144429a456387d63fca2afc5630bde157a912c02321d13f8e7f180e107b20c74046807b244a0fac7c55225807a0f6418e808d00f60cbc1f58f7aa42f3dec909c3251edd3f8e1ec831d007600647708325066246ac77d8eb11ede3e3c05082f70546146c77180251fc546ae18e9204a1f3067c79942a380320a8a770c03d240a3dea0b8d20b1dc2009487c815102e13f8e0a8819b21f205c634586d102e1392e2f086649c7b14e42ca46a1859e1a826f1c2cf06f52e1608f91aa90e3022407c42559c96378c7f1825510e20c74045807b007a00ec01b8019170a371477b924105ee48f411c9208970b0c74045807b007600dc00c832b063e369c6e182f7247a14b411c921690e320bc45b808b00f600f401b8239045636e41958f3490a749046e247a1970a010a12ac8711bc63f8c91f924308d2209423088d30c3a23341f7860711b6229c42986371c96022c044807b007a00ec01c823904563bb471e921304aa1e842c88f310a0e09b42b251b5807a00dc6e283291b9d423624984d89fc7378c438808d0116022491282ab08c213247b348538926214a6f1c66b10e2392c846863d0c3e48e46f191b51fc6489a921c46910dd3f8e01d8fe31dfd46d623488e2a12b009c02182eb0e2a1a2a846c87108d2423446d88cd08c223f4469508da36a161c4388e4b08c2425484683d911e94236438843d1c960f6484650959c960cdc92148738b6621ca846c90d12760fbc84a908d080146d600c8e4b10e211a417b8567087a00dc92388db11ea24e423082e70b5e24341f784010e7e1ce43ba87450a3e46d41958dc2a48f11a41ec88cd11be118430384930b5e234c922ca2b0e7a2b143d152439c9600f401b831f1b89490619583371ed9484e909923d105d3f8e29d8f989be3188c2744de3807a00dc6f88fe30686378a6f8c32b065237c2919c5b70cbd21c69198870a47b16341ec8824a46f43e434481830e4d21ee1f783fc90e33e4c01e803910e220bc9198439105210fc4134871a48219ac31f861f238248fc91e923710f610fc4385241807200dc82480e4a47f188c907523d807648cc77f523b84560ada909c58724260f6443d507d859641f2909c5870b1a484a6dec199033636f2918c08d011200f401c84c92462131a91ac08d00f648d2438c8fb030221c243dc87b030224ea91cc08d0112188426452358b1a0faa7aacd5f1ea948a62e085629c9748a49198039007a10e401d8f931f1a3dfc7258eff082248d430f8623246f245443a8181105148d67c9803d1efe00e472584110872022c31f866b1162357c414822b1e7548ce0468089007a00e426484c70c4248c61fa8436a45f00dc6e4522d833e3cea915c0371b9948a6046808908d21184264808d00f60fac7c65227807a3dfa912c08b011200ec01c82650c4609ac27482490551488e84d92218562487e38787d4a43b0e5c32f521b811601ec11c521983ca08ca90bcda3033236e290ac19f03363b5a909c86f0302238a908c5b702f245a68b48250a41f00ec01c824304d548362888560a41700f401b8dc503363b82904c03d006e37140cf8f34a40f39dc8af5205811a01ec1f543798d1e1c7c195837899a307fc668520385960c8417e4cf987b633e43995201a0ba0c528ffc3cf062947f62a791aca3f342c40c742e185c218028f8c07b00f2476e1698020831308040c451d9815a01328e8d0ff0c65470e39e8708a2ef1e943c0859ca26f1e043ab50558c8e197a790c60d0c593c7631486009de30b9c76dc50b0a3d2e9e0948ba6847716a4251823b0bca17843c1c7830b3908ee25185a9047611c273bc5af0926112c2bc8e0585ce44da47ec49311f9240628889009a2f18a4218495d8b5e142c8bb859c88e312342518470921714342ce4907810e02140418906914317147b548939eee37441928f829123369c77a83251ded222e2348590910b1dcc3c9486b92ba15cc421484788d2413a3f5c5770b06477c41a45998c3e13a6335863c83af13a42cc88a510d618448fc87eb0c06211c45087ab0ed6211c042807900b2017440e8237044a38140eb8f168fd71fac24b889090b73c8470981d11e791666274886b0cd6)) (q (ReplayFast.packedGroup 6 0xc5a7f1c5790ae216046544fdd865600b27ebc6270a22156a3dec7bd1f9715bc2c18a6a8f7b29bc2b98c3a89bf137c3de4fbd816e08e27cfc28503ca1ee23c3c4df1bda1e1c6f744df89be493a7c2cf55186e160c5344f558b0a16045504f4f8ad215e42bb8c3a9e9730dc2b78c329a4b00dc0568d249e8f04c407b4f458a320082725c60b1c953d0e1688d149e4f0b341bd4f1b850a0ab2786c54723fd33260af8cc89e1714b40bd859703d618e490e4f098a3a0baa783c133055516f60ab81968b7716ec04985bc8deb198c3e786f50efa3b8e12b85e70a7d2ca62848b292335243610281908cf7014c01a840b024219ec90148f5921a23d422388ee921b1134221890c87fb123c1f883fc9dc31cec3b284dc99a305446684d799af2137273fc47d01f1382e1cf83ea99d7139426446e7836e1b9c67540638136018a6d8c46d06f5361615987090ffb1eb489344f58116022415544f1856e13743b4870c89c30e6c709439f89ea13c432f42a382461054063402d805a0cdc19e8fd8805b3ee41a18fbe801f126c1d5400b811a003c03d831d07d60a8c005803d006e37146e1831f1b91003e00782a30016138401e80371b8a370c6d0831f09ee3722007c7fd0546002c270800f007a00dc08e86a71b8a370c1de831f059637242788e0b005a0e7c6c2402d8d3a00dc0168051013600ac35482011b8236c403280ff234a366a705c037007a371401c8d8f082a0ef4046808b0e460c1429c85c31ba10e7e27a839f0cbd36de01e803b0c4a15826bdc32924911e3624f808d011200f401c8037003217dc2f6864518de461c807843b082a1e34484487183a236da3fec2a3007600dc6d342a3807a00ec1518ef709c221c43fe8d7b09ea13c47854d7b811a1ff403d831d07d51ff63fe833705464942438c7fd004e0cdc151800b09c2003c18e808b00f600f401c802d002e485c722838d10e2048c7bc8eaf0b720e7c1dd80a1038a382c78d8201045e074411b8f349243076c033487189ee48123fec2a3001600f47b643918a2214ba151c33106560c94007800b09c20c74046807b007a0a8c90b83eb00763bd420a843d08b6119c764891b0c66463c2ea42a38072390a0b8c6810e1e174432682b08017002c18e8391006e1a9c2709205073235ea005c03709c2003c18e803b007200b40b883bd0ffa37247238efb0662048c20a8f8f054603847718eb1004a066c05080410d12437c87580c90f6e002c008923706091ff60078171063a0e4401b84e1093e00e41958329236a363c07084151b42134c3fe85010c7210f422d90b312351ff601b86a70ffa197c21e86392166250a0b8c4e1007a3dec0708037007a37140b88eae87231384007803d093a0e5c24d839110e23b8473f8f7b1ef239f423780e11242134c7574ee1806e126c4388391072e12746e48dc71b3611bc070892109a6368273fc31d093621c41c88397001e127c01e803906560cc47238f851cfe3e3c20a846f054609444848ec38bfe17cc21d4ec19d82371419d8f6c9d830cbc1908dc29cb7183c31844e19cb61382393c0a3033e07fc3938b7d0d1200140204e5b9cb600f4760800f093e45e401d80391d863df47248efd1e723b2620a819f10513b0e01e800f093e45e401d8039065e391477b9209081a20a272dc03d007200dc3538dc51b960c846e183991cb646aa760d149063a023403d803d007200dc2708ec31b8a372c1908dc31d820faa761c4e122920c74046807b007a00e401b83eb1d863df419d8ec11ed93b0e2708039006e0c941978f711d830e6472dd03101c9138601e924d09c2396c7be4e1b9c363eec1a28fbe9c370cec19e8fde9c330c94198832f1f99137e19784de8ac7105448644df86560cc47f9400f8ac6137c905849d001e127476480610e5b022c03d8e18801f482c007856309be3b24270832f064a0184045803b007200b400b865f07323f2c72e8f091e8a13b41c680a303fe3b0c7e1811b0b720e7c1dc81c51c361cb479344e1865e0cac7c5400f89be482c01e800f09c2396e1a08f7a89c300f47be400f89be00f47be920b0676158c26f8ee109da138476480611fc6022c03d803d1e1a3b040078f431c33411411b400f807a00e472d811b014200ec7838061001e067c1298f9f1e8e0abc0a0865f0d960e7c3468d191c313d1e01e808904da3f02396c0230e593c362b184df24163b842708ec907323c2e030865e9dc33b24030803d1fba0cec1a08fbd1fae0e5c7704ec9811600f43368ec91e163c342758d5f1e953c3601e921b1e8e0d047a44f0b8cda022c195832f1e1613ac90d8f4e9e173d547f84ec98076494c195832f1e163e4c336808b011200e427784eb1d923994007825305563eaa785cf0d09d63c2a929c03d1efa3dfc1a084eb1ef5482e26f920b2499454e8a99126a49b00f401b8dc51b960c9c6e4520b8ac6137c9158039006e13b40724cd1833233427c6c037229232ca774c11b02813b861cc865e89bf158c01b8ee109be13946e6472d83a208ba26fcee1006e37342b18ee11dd20c7401b84df09ce3e3418f86a70e5a370a8a4c03b0d653e36770922e9dd3494c770c5631dc20c9419b82e5007a3ba42728f7e9dd300f490b4ee180c2158c18e803d1dc2139426f84e70e5a3ba20b8c019063a0bdc28d80a1007a00ec19583431f023bdc15181709dd3) (q (ReplayFast.packedGroup 6 0x15bc99c535f87ee0c1c171535d844e089452b535b8ba24d669a8878ea6af08942e8535587ee18029a9c37705ca0e929a8d00923454d3e33f8472a2c3112c8b09080a69b129494847998ed21e629a5c22b14414d261158a26a3070a148c18280a68f08ac2e85345844e17429a0c22726814d0e0ab8560a683089452c533f87ea4c5299ec30b06e94c760ac931ca6771444299529d8c1e4a7255cc5111571472e1f891ca95ef16a457b5339844a4c5a99bc22503b94cd631284c7084e0f442b246f58c2e1bd25b8cb7108962d3a998d33117ad4cce11182b0a66311445e1532996aa113c5a3532787860e041d251cf80b2017c03c8087239d45662608f928f0f4ca48ac8787264d4a0e2499282a65f3fcc76684d31ff14cb6990827ea6534cbc9969328a65f310462d844918194cb6221844f18314cae189855ea65330c42208c78a64f31242228c14a64b14342cf51f58c0647d2991c0b1046d3eb6140828300ba4c827d5c05b00ba0a0a75fc08109853aee75d8fad09aa3afa75dc4d1099e3aea75ecebd1f56134c7d85321849a008298fc093010208da95ad2b507594c7610181c4999709fc6658600a1f700c487d4b0d8b5216c458653078b524c1a98dc5870c814ade2528447256e42aa98cc60b0ade421a910d2210cc54c5e8c89126a62b15842ae9313879e0c4a480c5b51201392e25284471c954c4630a8662a61f16742ef8662a61b1bb438582b0a61711a482642b78e0e0ada984c6e306e14c1e2d88b1ea4ff49fc31753058aee160461a4b178b6216bc58b525b892a496a981c4a321354c0631385190c014bfe05890eca5fb12a42518c78891b12346468491140d1236246849513fd4bee664827ea5ef17ec2f892f6a5f30a14140820d03894bde0c58564865b0cfc19c832d1f7144a68948630a5eb189430050a58d864292979c249053e09fa978c2b3243e426a977c22320454bb648590cb23454bae975848d0922278a975cc4b092a2782143c249050d1fde48590cb25211dde76d87f70eed27de24b848f092627da974c18f0ac14b9e0b6901aa5cb11345b552c984920a1496480f8a5c718843004d4181f2350414152e1892626822b5c5090c1a15aa8add15b0a614b7e9109188a5bb129480e52db8c4e09aa23fc47f0c01459e3039166a5b318941858430a5af052c27f42e185be0b8296ac249052a0a02969c00b10dd4b4609d8cda9dc33b8420252cf88be10c2966c6250ab5336666c87d49a8303e46a052cb888627b2964c249054209fa963c44318ed4b1613f812f01f14b0e28585ab20b7416c29051778a1616ac8bb52c181da326295fc3bf07d54af63128564a57703b44eb52b98c2a12a480e52b792aa135a95ac387077e0eba959c0910555420e26c90830c594ac62bb857918794abe30590ce91d7002c47548a78016229a956c0b900994aae1ec85850b9d4aa61f28094a4af0fdc010514ba29618c289bc0d1249124ae31284308bbb1d043bb44779256176c2ee85a3226e11da495c7bb125619fc92b52a7a03e4302952c56f25221ff43e74f218ade3c82480c2f512014a8e13492a1825a03e294fc0bd07d54a7622191f4a53715dc2e852998f5618ba94bc5870a223cda1c8c58707214a5686492938f22173a948c6130cc14a3e67385d1033214fa946c62108ba10c2945c2a104d13cde30f855a987f3cdc75084d31e75302625184a5187d1e1e2238451181111c61f8847089bf137c3c35289895231d2943cca509463262942c4a91ecd467e8cf8dcaa5071134202528181a6039293fd08309b9169628685a4a11b129421f813b22422554846527d85ce420293dc08b004149e61f1846309f549de225843f183d470e8e18a2aa4eb16843c087d10cc549ce87f9002a4e3049404a526f8ed649b63d591269af304ec6bc526b8b5e1942934d16f0a41499e225844d186d4996225844d1879498e115916ca4c315d48a947ef80161fba92fc00b1199403e302900ea4bb15e4778525b8276043a92ccc43088a303a8cdc445188d45c60af820b0391282e2d78a0aa2b3112c226843f184144fe30981810de94456092814ca1df2bf4831d13f0cc5403e2d5850b12553f762d78caa99f3029467c49818c2e2602703c09b20c535a60d18d68965315a4594467b877a19ea29ec6130a790de605283789bfb381c6fe4e1b87aa3f72692c0591a49248601489209af70cc46bd4e199c32386a41ec49d10793bc62d58ef09f1b027c0324f27817e08da6a8c48d22b1352e04f8d508f870ec43e147bf806a1efa680c3b31e4d33de0988e7e908b18844224cef8b52242a673c569233509b609b826c9457124c5154cb58256352a3cbc0990f2d31be029805719de0154673917119ed1e36323801701160724044900f21de00e401b8c6f0f4e030401e8cb700321914046838719720ee47c6803b195e07fc3c68cbf0996101c08f8d47222a32d468082ac90c719a4431447b826211ea92bc5e508ed49561e6841f0279494e0ab818ea4a30924133524f8c1e18b2926c6eb03c1492622f8438a46f15b40b685b31e2548761028194a437055c0c952178b5e147a905c5fd0ac148262ff826aa40b1a2402151ff848a0a028dac2cb060146ae1e5820f0b7d463e1e88137098d06260a98188a2930a2414689c095ef16c457b5031817e02ec27e4f558af23d527f8c6290c4e) (ReplayFast.packedGroup 6 0x4a542ce51338c0a478a49cc443127244ca9e9c03f03424f4a12cc61704b2426a0f8c05d00b207c440b5453877a480aa28c3b50822480aa27c3b9059e0bf2690c3491a41513619d8d1aa6fb0f642d7937c8e4b1cec392544b8e3e41940635449a43e4fdaa23c563118e095431084a51161511600588d2a88703b48a2441987de1062a20c3251f8d24262b184a509462422a1fc00b2873129446951298926113489453cf807a00ec77b84151dfd20be01d80390bfa17bc13545638ac620ba9b2c49707de1a0e341862c9287105483a493ba5d605ac0d781f292731eac39d887a91b7189c90745638ac6023404585c0916f144401e803b279d158e45b800b11b650cc4a19439127615cc12a800b11b619ac01e8039287e24e42c693651cde158c7f3543f8016236ca1c893b287b184c8d1928f8a1216bc3e687cf0fa21dc43be8681251d50ee0cc85d0a87300f401d858b0abd50de2c18225286b16c498b54338b060a9a45bc8b700f6022c11c822b1e7d4ece20388f5120610fc4a1525b8522496a93cc49d24f12ca63098b2886f30ed41bc44598c4211629c0c5ab27654bae2d5938093ef27dc9754edb8b563b6a692c1371a49248604e89208f870ed43e14cb1893232c2a0ac5b72829492e31190069e170d74785471981661c6233cc0310cf10ea6018924a874f0ea432e83a6a8630cdc0138042a0eb0de419590650f6e00440029074970b014c5c2495589ae2554332542f8616117c1ba542d8c0a1daa31dc5170625116622c863aa85708ac8115429837a0a0a87fd0ff0c5d509e10491a0a84b04ec24a84d8a84707e40fb82310391508602c805f0759507e02d805f090d45862499160a83b0eec2378de2a4f7021493d541b8c5210da86cd0d91a8d50662fe85ef04d1505e09b82a8a653189c2b04b71a6522dc2a0ac51502ea14c2620d2fd18823232a09cef303363702a08c24921594d563149354a81f47fc0949182a81b055c856540b84862afaa04d25f0016113446d41dd836207729e0d3c10886113c5e24cb1896a201a5d1ccb319622e8a78fc5e30cc93c663b5849f22bd3b5602d805d0509380678f8f3903a2383a6fecdfd1e3238040ed8ed4a3b7017c8ed4281826e0a02a03c3c30991501624984dca80701e40428232a67f17c499f4f1d87ea3c72995d3bd265550067988e0903b63b7a862c28f244132c686280db03a232c27c6c02b1f194f9e09780fc97374f9c5c7844f17354f9e22693e6a7ff29d40c08c56a7db08340e45329a65211449f65367a6ce4fd2999c28f26654ff66e58f39033e3bf233ec07d0cf94fee06890ad21fa4fe61088190909f180c42753f785120aca9fac2431e394fce1458afca7e30e0c1d253ef801636e441253ed96822d1c2268b4ea7d7189c9ef8600a7d32eec2528baaa42b0b449f04db99b72368c90a8ed0a7cf11445c553e586520d0c6e253e395c6113456e53e1848e00829efc24b00414f1e01d808b278d2bae5758b1308962be29ebc13501c936ee58984a3161d36e69eb8db89b1b36ec20a8d8ca7bb002c41253db84260642806c60b20191c9e0198726a7b33e442698eb8988312946384c09981231029ebc1a50332369a9eacdcf27a73cf40cf8f00a15b18a485653318bfe099a5b8cb7116b9312e6258bd117be112c5fd4c4ba662113c2268bc8988331042548c4a9b733bb490a8db8a7a33d9c2378e7aa79f161c30f8560a79b04ac26453cb82520aa20d0c1a11dda068c6dc53c98456488a9e3c03901120aa413253c5845620920d0c1a10352369a69dc2971a754f0e9e1844f0886307a9e1cc130892311a9e0cbc308922f4a1c6c38d0cbd4efe1f8848f269d4ef6312855ca777434486e53b98b2e3e529dbc07f00fa0aaa9dac2d1062d4ece285859ca7630f8c1b75195854246529d7d1910c654a4e3b89292a75b127c27e53ab81420ee483e534fa69e1eea374c2272441078637481e0a753487c33153a78e521cc2857c61f215d1dde17385790eed42be3348463215d19f604084ca87cf0f8c33e43df87ce0f7c04a52ef851e4bba9d2c6250c023d1628b8f44a7474c040104749803e05ea20dc749083511ce2f48472a5cf142c2d592e6a55f448495787cea743111c2268aeca5cf15f4973539f85560854108855ea73b0fdc28b92f4a73715ec0e7539987ee2afa9cbc5b30b562c7a9cac4930946472c892909aa587426c865859ea3e71c4434a41d38d0618ca0e7c5b30c0a073c3b587bb25861e443bd85d1039a4e020e7c1cf0f221dc486491f303a64e02373c1fd0dcd4bee39d83fe910322043c7525184924bec92853938b1641329c8c5ab0af608ac5cc91f2a31b18541f984a9231a19929c7c77319cd4e3624f901ca40f112c90346db8b161b6a9c5c57b0cc2440c8f95389a702432c33353878bc240429c2c22b270949a60b5825083b3117432041cf8a1617440e781d924d24e029c2c57b0ba12c5e2d48b16a707453c3948d00a703142c2cf5001844e40049bfd3690561481e1ec9206a6fb39dc94951e38f4a142c8f1537b8c36060429f53798792130a954c3dd25514dde00f83faa6eb35ac18d53738c0a4b0a9b8c5dd0a494dbe21e83fea6db084c8fc4ccb8c8e332a9b5c081099140368068630a6d31a04385536787ee40829b2c58d0db51e663cc84d6a6c7089c1128a52a6c308ac56553398b62))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4c03c80850472208c40e87bf102d250630f8d909087159c6f88d030b32241a0dac08501061c82074c9411086258c12f81a3010a006c2b380e90322063c4d591ea81d32044074825e836702648e240e9805e017c02c804f00ba016c77c8dff1cea3bdc7758099004603a407583b9059e06cc0da90da84bf35e44a5825f0ace21ac3118d931b2b19a431e4d938ace188c6c5865b0c79362e2da91cf05ea508269ec05d00b634f26bcc94b04be159c4d5d4e71fad252e4a58d03120d252e79b80850036159c0c780850106017402d88371e35250668188a4926312546bc484580b201746fe47bf80ba089c4d58f411282128c498425f84be1efc8f548378be6482a3dfc079009a11a43df480b80be016c2f888450932121a3dfc05f00b2159c83b86430cb2196c1d5942106be473a390cd030551097e12f8721129615ec41b47219a061efc12f8de70ace14ec405856d108637c4042808305521c82405c0850106006c4a98df1055206446d447bf84be340c0428083055a0214390c0870b8a374a12fc0850106017402d880b04be17cc3138f1a84bf362c390825f018614e46f3805f0ace539c2ad85fb08761efc6f48415105615ec48947bf80b637cc3df8d9e9b23021c04292289b17021c042805f00b6159c6c584890be217ec2e0855a9b17362c32280870106017c02d94ee9b17017c02d85670932121c2f885fb29ce156a12fc80b010e020c02f805b0ace097c3908d8b0992126424385f10bf61b442ad4d8b80be016c8f447219bce021c041801d0ace131c265944b0e42115c27282f71af623b2390c72112a5362607f813e8e43159c2bc88ed0dbb0f8c1ba425f9016017c02e805b0ace097c6cc8db31b1636d423786dc84bf362412f805f1b8d1b76042808300be017402d86dd273e3c6c069908f0bfe122449b46dd810e02146ca425f9bce0b3c1dc880b0a72020c6c886dd06f61cac886911d060a0bfc203832301a6094c12f81891b551b7616783b90a72020c02d85670e42034c6c986dd0e460bfc1918d9d08de376a390c2cf077214e4042808300ba006c02d84070c4a0c1439090cd1b263c6c2fe92e89b23379c16783b9101614e4042808300ba016c6c88d97063a0bfc39090cd1b263c6c06985ff0be64b3a6cbc01d05ed3656313825f2451364e129825f0312365c2378dae9b230b3c1dc801d06f61cac88682ff063a0bda6c4c5391bce017c00e805b1b1236546c9846f077a0b3c1bd872b221a0bfc18e832305ee3642405d1eb10163cdaa77c49b0da5512e0438083098e11642654f3780ba016c14191cc8f7f047c060841528961efa405c61f010e021403c805900ba006c2b38df10c7a19642e082391e6e07d440554ed8cb207d28f5d1eb12a5340e02e805b1a0553ae0768810a0a30f8c82854e98936131a6f3c087010a17046f354e7810e02142e0515b8b6a456aa72c5f304a1538e2da852ea9c30fe4a565093a9c219bc264862321255386310866ea9bf2f5c24a89bea9bb27ac2498a06a9b7125424989e4a9b30ebc1d582e506ee2572a6bc021037e4cb2a6ac381096e12028fac5a923e90ad626882b4a7534ea49fb54d3852612543b5529b8b5e4a6a8a3d1470f2d53462d790e4a99f06f413f50198b5e4062a66d0df0e9501ce039944ea9970be4218418783fe061aa64c073008d531e86f8712a98b0dcc1cd8374a8630294a1850ff8c2243faa61c8f5123553066309267193d52f622794bca97f30ac9338c0ea97b114462a53bda77a4af41858596a977185c14691dca207198c8819238999709f423d8ccaa9730a2481154b7843224eaa5ac211217a05860c7816104a152ce0b69238a963107c66254af842247e2a56cd331e8e12020eec28b03b942c630085652162084412d818ea957091c12854a9846a529e2db8179248d52962db8530a84f0f44a13428182620a02a51c49b090152861158a1ca93f468c56b4077805e028c0fe8076a14318a4850441b8c2a106c332549d893203e2138c23f04e111fe323847f050947be30891ee8da30f448b9416f8daa1b440b745378b6a14daa4dc5690c26421aa4ccf5f0a763bcaa4bc38305c54cc62f89330973b055c12f8b9ca92b0264022530f841e07223e4c5a9292a1e042ce930f0bb61f22a4ac7d10f4a1764331549387820c629c3c4a3201219fc9c38660a923462490f9198a91f181c24b876aa9175234a458aa10ad22a92a46c5830aee15bc54e548b8af615cc654531991ca4c64476487f90fe0252a3ec02528f952260d48048a90f009402154858182031aa41c1670385520623680f8a8ff18ac2cb511ba2360102a3ec1a500811e9e66e87a69e870d247a1547b859e0ee417f54798046010aa3bc5b10b5e2b92a3ac6110c1e2d0a75ec6690a09344e0548d129d773aec75e5473934225d40c08a02841714442c3853082bf057c105818ea8e302dca37c205047151b61e382d9063551ae1aa804c82e3468c2b9822b0fa205c43ea516b841245ac81a46a5864e1a92a34c65903e5519e1098194a8cb34ec86e8cfb0581518e10c85d6a8c3034407244598cd211620ecc62103b14abe22392aea8bf091430041d387de110c0e9540d848650349fd545d85220acaa2dc5ff0be610d2a2cd2932471515e3bf87d0a8ab468c8818ce6a52b0a343b5493b8a161dd43c0893b0a4142463229090a3c7) (ReplayFast.packedGroup 6 0xc4a8f4c01f22b60bda8f3c3bd082a0c12229c3bd09a2102c17e94cd08a5458e1dd9162a3af06c470b51c58486502c9d151af824a03e28c9cd6b062d1a4622f86909fc73f8c2b4857114d13f8e53585791539379e7f18de6a2ef15ec2d88b99246d44ce31f843d0809447e2d59132a23b11a486dc6230c8143360668249251542b632d83aea0a3090c49e4fd7a6ce476c29a4fad81a2116c7d4818b00420fdc18784369f53090c8564f4f861648327a5d37f0ba13d060a485029e6f0a4414489b293a7125c4e94e9f87c6412a636cc6d094a322274cc13126f13a2612480fc9c6b17c42ff82689bc3233c19b8de09c6316bc2b485090b9e221428f4dd38076374a70bc5a92649380e2db85349bfb537424b849518b537ce32d8659074a0eb405990ec8d77181c9df46b98bfa17bc133469b876e027c23780f30d761ae4357869b06f600240324d5b8152356a6f4c3a70b7241e424d83ae9bcf3d3c7a549438142250a6edc07f031d374e0ab890e92af0b441894045804e0cdc022447988f203e2101c20312ad36d610192189b670cac022491f876a046c1938411123e003441e491f864e36ca1e5c3cb0412247a6d9c11b0822364a672c3b5063e3392478c2d111e136be24e83ea9b3304748d446a1817e3662136c2af04d90486090846f0d4136ae24d84829b53154c2ac86009b471a4c39b87c69b3f0d4c68a4d9d87660f6a6ccc209223d365e05080429b270ea417e4d918086002417f4d79863e34da675c6b50e6e0f6a0e4c6d907d5059e0b381c896fb028ca3e4a438d6a1c8c18149ada0ce03224d5c4150605255e0f2823692970f3c18d49418266034a093c0bb024d0df61d982cd06f924c616782fe925b0abc9db492986b2153c5218314923f00dc05b809492270f14675490f85ae008247cc07f0102170a022c0a5008923de1a7804c91e7101c06340cb819610ea478c34d1e19233e4678dd906563f12467c31f064a37aa465c44d155922fe211841d0c0122762678eb0913338c42678e3490ff2b34569844d15b521ae08d84110191217e2268a9489e30a4424a84f0908b03d48ff4843852224c241ecb7d0752069e00882fc833b06747738f010336373a0cec1a7034606746d141a79da2069c6d348359df63a6c77f8e391dee369c1db8942905b0a14097827e905706849ea4823892612544b7481785220a244d6481195ba125c4c2480b8c4618f2402c28f052226123f5c32b063e37723dfc3351fa91c8623384610981179e00f82f681d312748b24015802a03a400a85e70f7e160448088e88bcf477c8eb8721002a16042b787eb100a179c681888f120222722f3c0150c060a2c0d887bb0ef6167c2f391ae900b017c02c848b091e362c2da9051119d1fae00a856f0b02217c480884c8f7f00542b789568e431fac3df8721002a202c02f805b0936121476c849f029619b48eb882307ce0f5441e47eb802a017c02d87eb0936471c40e8805102e110c2bb8912900b016c02f849b090a127c02c91df0b6a475c00783d509da13ac41147eb802a23cc408844f0ade235c480892c8f7f00543df849b10151efe00a8059003a1efc40885b50b024ad417a88d68f7f1efc402894f23be475a3dfc05b00be34cc2fd84850c8a340c2b387bf29c6362c17a85b5205e20f23dfc7eb05121efa402c05f00b634cc1f680150c0620ac2da881722ae125c402482b80b6017c2428645002a18ac02c800f0cbe40bc337482380b6017c24385fb0be2471c00a862b010e021400e856707ce0c4c2e0855b0b024c6240ec81d08861134487481d91e2111c47b46c387de110c1ff410f8f821b0c0874817802a15dc47c4811802a15dc494480b8b0620b23f5c0150aee22fa3dfc0150aee2262390c7eb002903a60748583106903a62bb8015802a03a4390849b1db11c8604380850b8224dc4a384a3010e020c2638d03114a53ac02d8e98802b0054043801d0036159c390920103b20c6a390c015010e00742b3861f0e420c4c23086408e4311a430f85670c8103a600a8087003a159c0748459062642bc18d45c58c0e4072143c6450467126432f40e9846621a4074866d010e02142e08d57202a16dc8f5423380ba08cc0748983114a258c4088087010a016402e805b0362170473c8e0301fe052c74f425fa0124c42074c08501061c8407441058c0a45da074c2331196017402d8287114a0a240748087010a017c02c805b0b82359c7d48e171d12097c3e6876b020a204212fc05b0cc6199c30a846f123e32c449b423390d6159c119893710220214041825f1a060ab212fc05b1f56479c4524233810e021400d8499283e17042f885fb031e15720f8c5f30bfa156a074c5a912c501862d89192805b159c198802c802b097c2b380e9108600540308623010a01e402c805d047253b431e406180c200544218087010a01e400d85670466090c12887bf02f606442e08fd680c300544218061010a020c69e82a880c3210c00a8623010e021403c805900ba006c2b3863d0cb2018411c85c1032207c40fa92970d3d07c642281f0802b0054041808700f2021443f88430ace0aac4a080610c7a188440585c5102e068c78148178106021c2658085055620b4942882a8f7f159c9e940618ace018404380850106005403c805f00b2007402e805b0cb2196c33485c11f5a1b4c11c848503ea)) (q (ReplayFast.packedGroup 6 0x264a3c534f8046525299fc40b28a549e633492789e1705647855337806e427a94ec60725394cd61fa93348eef16ac3bb5001851e4002993c5ab27114c062d5938aa58716a496151e787f24cfa8e5c28904e543a624d93f09e3b191478e43e7893a0f9a74cc49b264d308e24791ca8497092c9804c17982e12946114d89899e3d8a1d4c47d1d31060e04d8d8882ff047ca424041882a00cc02091e70302060c87440418e460ea4349817f00814c8e0f69322a413050c15f4fb9893a141432c83a488f304c423c420f841e4342572c5f12411233e57288cf065e0c9c1908dd695cb2b947dc833b0666377a7dccfb906823752572cae51f75214e4298f7aa64b17bc2fe85f523254c6624e85b507c60bd41d2530b8cd60ff297acdcb19863e2a949c2110329415e82b928089e304ec2784955894a2552937c60f089a124c31892258f561cec36152078b16166257ac13b15e947b6288920d0ab6084c8835191831605a28bbc493240d455e3099145a51e4a4285ac60722ad421692580d29fab1244076934e9dc746443174de18cc642142e94dbb8c0649ba6c6c64d28c60b1a685c61f0c7d339e2dc905496530a4c2d887a2962b08fc6854aff852250aa57ad09b243e5172572cde11fa92b862c5930a95bb161c6f84aaf8b624cda50fc5a9275d28567918e1503a23cfa4c2c051005e0264912493d878a0faa3cdc0990046010434490eb21be01440178123077a0a8c20a90e9002203240c1830482df06640a881db005205ba3bec22522ed1d0e3028607181d14f6284929128ae14f22e5c5af25263b6a29fc8810b9d06e602a81b889b3144497a42b7a346515c29f42b582be0654108827e82030404310908f08c2417c431864115c6036c6b082a51ec904560af90dd050a084409782aa820304045658adf15ba0ad44c28811100a045447e8ae30cd241dc31f861f15ce46c42d782b6822b2b2c56f83ef056a2134425843d08ce036407183ff22ae2b8c3a1873b0b4e51dc09d86c50eca44241058535022a1374a12823505e606cc2e583171b19040656e8adf07de0ad433583fd20be094421e8abb0bf226144088101051a43c48ab43fd84a217cc31f42b7942a286a15ac60715b906b631c865e8203040424e8ae282032b74080843f035a188456f410189362b84245866b211e2b7c08085af15ca0ad431e85990bde2b9ca7182e507fa1ce4804934c856b128450f8ae725221f3439d91ec835b10f43a84101887e0fcc2508a2b0e721cec33f8765228a181c245915709b204044c240db835a036c15a893d087e0adc3be8adf0b1a2bfa3bec77d056e423c50a879a943f161c2c58ae4942b2854572858702e22b9a50ac58d0b1605c458a477d887e285450f42b78efa0adc50aca15211e286215bc77d0b5e124c303843d0ace4704335879b155e162c40282b695db358434f8fa8955f16bc2498607287a0adc148898e8efb16bc21f856715be287c2c58b010a1217443c887930ee21df4673937b02d635845574a15942a286c2c58a268f372b2c2c5879b15ad24f615a80db035a10f42b38add0b1a162c5798a1d15ea14242d78613251e174485a92910f262bb424f84a30efa1884577853d07ea532a15ac2b50ace0a9a43fc495130d219614a824912790ad626682b510fe2be4249860715d6036c4328589163a05c451448658ace2c642d782b70eff0a444c942b7a2da1dac26a82b6856b133457c849315d610fc58282b514521dfc55b42b5a0a235847d4829b0d3e16248d640db835a133415a844d087e2ca44328869160a3b8c43f8dbb156e41446b08fa904860a6c06d91ad02ae4e640104dbb856a11340d68b291452133421f8b0515d6124c3bfc6070ace2c7c9838dbb163a14349bd877f0efa1f443c993249b774c1c58f861710d22194266858916324c645648647048a417c0b593a527160fd46dd5319a60e52ec4c94ee3856a11340d68b29045628a2594c43d1652187c2c58751159608ac50d4b29887e10f47718adf1602163457f8a1f04562b3c8538751155e17cc0c0926916513b8e8478ee326922b5a771c79b045628562b38a1b0b1a28942d784930c0e3b8c50a93190f221f34992c5cf099e4a4298cc77119ce4ba60b58d609dc716bc8c487cd0ed60a444b2479ba11e159c565858d15aa2864309928f293d0ad610c81ad087a159c56e8a1d29422b3415a858d0b162bcc57a90a7155a186c8478aed251e4d3215ac567056a2be457a860d0c5e1ea437987b10efe4e8450e8661155a06047714661a81a35822ead21b2956064a15ac1ad15ba2be49d08a1d0ace162457985af056a3ea4556861123de1ec43d486812012173c2678660856b06b456e858915f24e84312830b087a1a7c1288d610bfe17e4a57843701aa0afa0d6c4cd063a112c228844515d62bb48478acd2942112c2668451063a2bac2228aed211e2b341ec85670baa2bd42c38af3143a08d42d785d70f261e3c3cd86df20121c3c15a81ad15592af634f8d60835b159c8a08abd282205f42a781ad065e3cd215ac2b52135175630988810ba94b3e23091c08d731ae42ae52b5888e396a94bc3ef0c1e1a0a83ac3b520e94a2e08d813ea50b19ac16151978a92519a855c2f50a6d345e8cb8d1688e742ac3e686fb0ea611cc139521985260a345645215807a4852905c0f701f604c424051eb9ad6) (ReplayFast.packedGroup 6 0x93c6ab86011d2a3e8c6be8e2919ae02ac7d08fef1fa6247c7634cd799ae3d627d0c05700621aa433c8723018251ec7484cf384520da4025806f02ae00dc8db90bb040a152411b81ed1aae3e82669c2c904a614e41e98cfd19a633ca7d1c05b202638bc07c4ea581523a927d0ce95074d290e52180c69d53030ca0c803705c600826ccc4d31b3108a611481571ce34fe49ed8f6a871b522c7ce422982ae01bc071836b018600dc1c68627113208a4043801522e63e72031ce831eea3adc709811f00c539b6391933e9ccb3ad470880ff1d0124c6076918c84533d14010830906da08a42ad438d82ae01bc071893101be00dc85d818f217a021410982bf1e8a0084184836d0ab640142f682e3071a0f8c1b64063805603fc0314e619fb646d47e44e5d8c5210dc92185f70bfe35ca72bc6050c0e318271bc89902bd38ce1d983db2276019a6b9d3550041335e6b98ea898d331a4208840d1fc931a67f084151ff5251e4a38415081a3e824a3cfa308223ec22abc41129910dae06b815706d64fe4720436b86d6155c72c438d8cde0e2e1c5838c86d7155c0ab806f06d600dc85e894706aa0c24010805900be0e9a4a3ce1d002a39ba2abc0e300de0dac2ab8213022e0db244cc627103b090c134436b82ae0dac9fc80d71c810dae025836b12520da4037831d02ae00dc29c854d0b1616242a2854901ae38dc0c680df1cda127c9248503113220747328e611cba0edc672910d0e660f6c0548e32903b090c40e89471c5e310240ec49f048609a4301881d004238bc4fb8e4513da2a0463985af18d22bfc5f04c6998d20a5414e93e7174a025407683d319ae33f2722c40b1c89226624f8e5709a2226272bce571cc939b671b80d702ae16242a6824301be063434f85490a8a012c1b5836900de00dc7388fa500b238b471784c11cd93e962c4869f0b723e9274ac05f1d293e9671b815706d201bc01b83a7075e017c32b8e9599fa0082747d17103e939c673881ef2646412a738ce7100ba01648fb81f50cb21412738d033006e008467e8fb89c5f19147174e5789a638ca71bc0d70a9242f472c4e2f9ade1802716d2570d2135be1fc802099fb0b7ca054cf58caa45340fa40f18d321a74886873705fe0f6c73084d51c5d031607880c499db110c2268a8099a71ad487b87230d960bfc67e8d6f19a633b407f8d1299e7333c0648cf3081a33d270ec62702ae156c28b802080df055c1b2806f002a00dc7384cdb8522336a6bec3b507663f4a6b9c91f1e9924c6826911d2435167e514822714c10d8e1e884ca81e31044521406f9cae38dc1298e2d06c60d3c815831d02ae00dc8ed806f0c8e19146be8d731a8e4f9c1da93f90a7203c2037c03702ae476c72b8e3704a638b41b1834f20560c747d7859f00b602148d6853900de3f647f483b901e101be037804f00b6395c71b82531c5a0d8c1a780a91f663e02037c085235a14e4041805900b6395c71b82531c5a0d8c1a7831d00ea03c403781cb299903c6078871f20ca21ac6678e9481e30c0c49884111fd901be0378e1d1d1e03fc7d280f100d1533604291ad12021a7a7d9c11b076a247c33c80c11d293ebe71b803702ae189c0c880851ce30bbc0104e5781ae393271bce2d06c60d3c8158157031e42f406b81fb1cae3e047d7891f1f6538b606f8eb68b3f093c48741cd8c5e1eac8648ee3039a167a713ce27023e046c7384e279c4e04647164e29a99a38dc08c8e28a99b047c08d8e72a99716340ec51318c0644c2494c3591252153c00f804d00fe0642a64cd79211342248144cd580a63352a57c40d02fd36661d980a91b324612a55c12f04f203da5a3cb4716da0bec5af54a180fa02441f5549fa006402e8059188a937113c2268ae29bb7376c0264f51806e0082796c3f5086938867968e2103a23d423a7c08f0e9d525607b80fb0112126c9c493e0a9130bbc8745067a0ce05fa69bc3251a6d52161218d30a8fb055c01d805d02be090c487539780aa07f488850e7817e0faa69bcd37004e532267fcde319fe513a840d25b092a439a087c291021d336666c91a29c6310f471883d5064e13f424f853c9ca3102c2068e508e4b4e5c58c85ad19550d1e22090810e4a0d1aa3cd1eb0ac9404637d875304e617a4808537d8af24df2a3bc0b5009906e60fe80a70371210e1ec8842a8cf128c2394f1f8eb61d6438087d31e3d518e00592f110dd515e2d48cdaa8a715dc7c2544b8b5e2bfaa1ec5ab1b754f569ea86caa83f00f41ba88a688e703b42488472a7e338d41088ae48d0b14b434253d5a1ee05fa68cc0991a314b4624a92d0a7a71eec80e86f90bc6472a78fcf1f23954efe04d8066a75f04eca2e53a982764fda219c3f508652716a6f8497092627129d1c13b275112fe1fa9115029a12fc24144338866120212cc49f01860962403c49f22a910ce1fa880720e210ca0b3c5f30bf217fc0b353a18aee16045c8828d13ad4e7e7a3904709f9060e08c8182a68b16c49a2453d8ad214f2348c6250d21244e09b891293570ef44d5491f8152247a9c5c11b01911fae19487eaa7130e0ca7041dd8b5a07728f3c5af293501de02a80768147028ca4451a78bf6479a7a0c19f234d378e1dc8de29a1719ac68543e987d23d026bcc3b51af14dfe2dc9090a1c707a484e43cb80be0f2a5d1d0e317454dee24c94d4a6f3))) (q (q (ReplayFast.packedGroup 6 0x184c4588fe11cd63c4420a853b0db63ff241ec8a7011a022c01e8039087a1164458886b118e42bc41e85c308161034731486b887a11644588443115920f621e84591162229c046808b215e23042e1883d0ae6207a41ec615007a00e436d8fe7082239ba36dc58d1176451440f4459914e00f401c91792486127c3f588c708b219a436d85670b1a207c460915711751fae3f592a511811fae6db856722a51f0e2b187bf894a095495788c68d5b180413e94828cf3183c30888748aaf0a2c14689928a6314c46f694411fb107c62fe85f30bf217fc2b0936d03e1154e2cb856082cf08340b3454d81260ab2298ce1b0fd637921b5c2f529c50c8e2b68ffe85ff14540ab853084b73e647c083bd04b50b7e8b7938084b73e0475b8f8f1c9a250c6e742298b9a3d62108d305256232aa0f6c05b24e1077624c83fa832f11ac078c7871f29037637781dc8193514c7aa8f850af629ba037c0d7069e0b44494800d006e01bc0648315010e024c8f4819681930d3c494800d05a2031617b85b5248d01be1a7804d05a20d3c7f8803700f202049ef8315062609a40c5855301de35ca006c157001a01346ed807f235a01bc3138079006e090c06b8899004203bc6b540a786461efa037c00d009a02048c0806e80e33f347ef831f1fe501be0ab800d1bb6013403f91ad0c4e14e405c8097010201f403c903d28ee476401b8e1d00de0314053843d01ae39747c180c901ba37dc0388e5e81bb0ed41938253123e104412d8303221a1ccc1ed843d099a13246fd80711d890326765853904a6399c208886b0d6a1c8c7e483211cc1029e05380e31ef9029e006804d00fe46b401b807902ae376c70e91d9207a189c06280a7007e038c97a40c58a5a1a7c67a9484814f00348ec80a701c6383a053c00d009a01fc8d6853900e2038c7b8407199ca01c438d851b0d2e1a7c0e5902880e300ac18f82cb19ca531c175406f80de01c40718fe080e3003481e806f0aae013403f91ad006e01e40ab8ddb199202e403e91d9014e055c2ab81cb229a01d40388e1d0a8a189c29c825328fa090c71780f91fb63f0419980c4814f01bc06b8e6280df00dc0ab800d009a01fc8d680791bb63874053903d199201ba053c037001a013403f91ad00f2055c6ed8539014e03240718f96819301d403882530822032435a8723060a0b2401040a7801a40f479f8037001a013403f91ad00f2055c6ed8e1d014e45340e5807501ba03c45ce8f6a81e307b4006804d00fe46b401b807902ae376c70e85450c4e14e405c809728ee47647338df71cb20c9c8588f5105920b5407890271cbd037606e8e4e83db39ac5ce8fb4814f003481e806f80de029c0fe80e31e5d029e0718f5880df0034026807f235a15140ab8ddb0c4e14e405c808100f240f401b806f01ae38ec0fe8e3e80df01d403882530822032435a8723060a0c0c16482cf064e4f7c71783871fd500360ab8037063a01bc1b580c301c608a41b48929001a07ec0388075235a494c29c854d0b1215142a482530d3e093c44c82110cf2029c02c81ed03d240dc6ab82c919fa0b7c2ab8411135a0bfa2abcf4d03fa3caa16fc55705be3d240fe8f288aaf1c7c8328ccf1d2d029e01b8157045224a400681fb235a494c2a685450a921624127836b0186226433c831d01c60da4108869f0396094c29c807500e201bc05380c51fc23f3c712908905bd03162ab80c1199e03143568fc11c3e1a5c81445579d223a2c2ab8df88cf3434c7d190b085bf3394a3d8fc28423094c29c807500e2055c6ab90b11f463a4c7fa8fdb01820312053c00d03f646b4929815704520da403780371d2a195432b83ae801b08a449483690096038c06f836b063a055c01b8679093e048c0068211217a4fe412985390b12152434f82df014e51c40f68983053a03dc12d883d00be3a5481b80951ada1f0c669483d801a055c9fc82290b12029c34f81ed06d201bc1d3425b824610544d689aa814f055c114800d27f215242a28539217a094c12d826106d2037c33c849f12520dac09180e300de0c7401b8d5721623e8c63480c90d6a1c8c4d5883d014d0f4e060841514850b7e0ab8229001a4fe42c4869f0a92151485e825b04c2084433c849f12520da40258037229a438c10181eb05be3a3c1e99194801b0dac061800d1c6e46e2006c22906d2037c33c892906d6030c18e890d0a92226485d8f631f060edc09184151afa0032486c22912520dac33c812306d2038c06f806f063a055c486921b03224f6c129808f19e63e441db883d082a003406480ab01521ad47538e6d1d4520f641e80ab1d4920f61db812319ae3a42006c83d001a364a6bec0ab01523a82679d0dd01ed335e02990fa85bf017c30082df1ea119e6114892906d2038c06f836b00de055c01b8cf319ae19e405393db1f21029e18e81570a9235fc7fa8fdb1d963d4c7e48e950822046c05382cb1fd60ee46c94cd784520dac0618157006e465c0c7921b010a023c049854d0a8a38b41278e2f09963e6a33cccf3045224a407180df06d6030c0378157006e35f48dc819127f24f6c042808f27e2335c7cb82531d5219e4714847d1d9e247c7f24e299d1209fc07e46798156030c7138e290cf20ed47c14679806219e488880c121ee3a444358e729c5301540298e789afb094c061831d02ae14e42a685450a92) (ReplayFast.packedGroup 6 0xec9d992b524be1eac249807b87de4bea01dc041288a010401e803b0072002ca04807b10de2b94403913480f7158ca0490030f521bcc3d5873b24be124c1ff83ed0bd2201c308800b007a00e421d862511c6060412b4063847e0a342cd404180c6117c21e80410ece022403d91548113018c3b384010ac623f448140638ece018c3f0803d00724924020808d011253a203dc49b1211018e01b803901ca006401d803727fa0ae47b24041806e00ec00c804100c60af40d087670fc203849fe40638f1a00ec01b801700c6197c03d882b0a5616e40bd407b811601ec3f540638f1a1cb422c404180821d9c0d0819b0fce1d9c3f087d901121d9c04684c90ac600ec01b87f30346067c031882b06ce30fa031c0890ece023400c84c90ac60c74045807b007600e403682bb040608dc13290dd039605e407b8e2700c60d9c2c785390fae0f4c71584d31c8d1f5e04480f71cca1f5a1e9c03d1ebe39ec1de83d280c70064157803d007200dc12d8e4d06b6018a3f3c0190f1a022c03d87e70cbd1fce01d8e9b014200f477b80391c7200dc41a93cf1dfe0d9c1ad891b077a3c0477a857520f9066e04680890076132482f825101ee17fc24189091dfe066c77247ef9b4237342698dc88fcf1fac16340418fce06843b38563011a022401b84c91b42373426980408fcf03843f347eb83de08da3f3c76703421f8401b8dca8fc34ecca61404183421d9c0468089099204e40d087d92456010448d922f0b0600dc1b38dce8fb300e401b80e4834300f401c81a1249115ae01e80391d8506860d0822d807600e4572822c83431d9c0468089098e0fd424f85630072117c34892310ad6182409c81a12252498447d41a1803200ec01b888712b2060477982b903421bd23ebc80d13021f823e1c1810ae61bd23b3c4650ecd1776173850924fa177490b479b88ce1d9e00c8039006e052c07246c3a76621ea33cc22b253518c6060846d01e513d67db8f050a763e9a258c9471ca912be3089130880311a422f891a845b00f401c845f28350066200822d095e12c42b1801911de23d430792b50f661da43f9813b0cf2509200cc4b10032022403d814d0ad512c601b8039003211940728139045a12bc20087f3052236142b386c2895f1004258890288030064258822d007a00e401b8401095e11940728139101a0a4424b84f507e20fbc499891b096a492227ac2b3007a00dc383873b08060b949d844af8962158c116840100322034824923d052215ac15991c3123510062008563045a006401c803708ca039409c84af0c62006423280370072039427a822d011200f401c829105121fe43f39249048a12d48d7918289eb04e400c822d007a00ec01c803709ea39047af8ef31b8236142b381a3298a0dd47048cb50f363d9a361c03d006e1b72257c03700720064200856308ca039409c822d095e236c31887f9122a0a4466c46318886396c3d587b50e761c3c85186c2880308b400c8493089a100409c813b0ad618c43fc44018802113426680190f86483c30491290cf300f48248eaf007238ac20a87d688031134266801924de1d9c3e1867908021f5e116803d007600e401b90490ff238ac7578e9b1b420a44764914a8f871134249803d0072492424f91fa8ecf49bc1168019027204ec3fc856b807200dc22f80e4880319e48944041807a00e401b8d8f082a371200cc4b1045a006420088eb00161f6401e803b007200dc92f87c30ac6502424987670fde04eca128e2b1d5e3a6c6d0856b09ba0ef409182cb004e21bc05280408f87497c47587bf801600e401b80e5087a116c3f788d3092e18c69128e5a8ad7002c41786310c9a0a3c42588db1ac205e4471816b0ad6237a318c00b007a00ec15991d10e12159c3d693290c6218344714401880204e411684b111d6002c25787ef11a61efc1489100880304e425888eb001608b443787ef052249cc21e87d6803312c400c88eb24be20bc01c803b15ca002c3c693f50fde234c24b89388033002c01c80370032237c20080e5001621bc09c84b111d6184411687ef05221f0c8a587d78f7e45e424f94628f87086400588250f86088c0bc884a8803497c25888eb001621bc308843d0c621eac39d840125060fbc2b1845b11a5006628d808b0112006417b82ab1eb91efe3df844f089223ba3dfc8d308862332258d23f0fd61f5c3df84b10ace08b400588df0b5e46243e88681278a17423f5c08b01120aac04688b711411f5e3df92d28f8700ec01b93ee8f7f12c42c5808b01120aac04688a08db708ac79844b189620764044807b006e11a482b44b181160224155800b096200f401d88df116e3da4a4c88e2896312c400588e30ad23da2258c08d011600f401d861f245112be01d9411278d116601d80371b7108b6453822d08b21f0c22f88b088b3158c22c87bf1161116601e803922f2490c24f92310fd6511a116c8a7045a22c422b8458845b229c232883d0db6231c046808b007a00e443587d7045a14e42e18fe1082a39aa116c4af0962182c11647d7914e00dc2b383e3283d08b601e8039045a39a420a8fde845b230431887b10d02229c3eb803d007600dc2c488bb103e16bc94d85cf045a0f541b782e520323344456c1a51b5921d64a38e5290d720f436d9155118d1b6e453808d011600f401d8039215e118c46085c308b2)) (q (ReplayFast.packedGroup 6 0x24e60408091029924ce06a826492534ab4072491b8486358434f8266922b01f49b54911852226c2487c13b12e12436538844714e9242614f82a10129240e1478ac291eb132409884868c77157c2ae83cd0c75109e2fd84270ab523be2fd8429265123ae6ac80e48b9304dc04a44f184920a5495192d4883715dc315948b0c5613c420d80c901a200542b38691061617ec89b9329097a12ec0c6809507c2012ca17441ba91a106c278862b01920f9e336814b07cd166e14a82c28973126428284ff09720f8220dc5831506160c52d88c70522106c54684910c06234c95c441b89e2160c46380150c8a126453b82430836062c01083f9157d106e121849707de110c32285830c4e180c00a856704ce09ac06180cd0836127c475905f0b3617245948a2491d741c41548483042a17ec2ae48cd892e123c4fc46b98c4e081c10486b88b9305cc47d45c7894a180c47544f1919a160c4bb88f5291a160c00a905f1206296c47785c70b9213c42268a769207189c124829525aa260c1348159254220cc43748ef8b06296c14888ee91f721ac41248eba2f623ac3b548f5919a231c2c188d314920a34477d10f14ed23ae2e392b691c7536c24b8a0091bf090c46dc6f304a1234e2c185a9153d23362c18a94918f160c4bb48b78b0629da408cb2f13322d04403c291291d11661fb882e86e311641b889ce8ffb191c36c47df8fd6201a37dc0c9054d19d61469303094603b480887cc895f0a34a3344738c8a1264861437188b2125460643238b5624ea15dcc17094612a460c427181da12448ea41cd8cda1f7a081c7430206305461b8b4f172e16bc4ee84972975040e06482bb039a1d0c859860b0df60c8c6078b41139e16bc0819063139e09c4a5d8495181a19b4609937f03622042081cb41178643fc257810306e22bf2191c1cd057642cc37d860b088611cc33a860b0b5e418c2268afd01ce0c8c24b8dba86470c8c65889d48ceb10f45b88b43093219d2239c2bb08e61bf63e686628df710f45c58b9b088612645c68675996212d4829843320e20b6421c4473981e275c458948e86e31ff437e42bb919a2e5c14689dc839b07345cb89dd051a234a0e6c0c9119a0aec0e687430df622dc1b8860b057616bc8ee4371887a303c61289d706e211cc336849f029619d245bcb910b5e36ea37dc2bb116e184446d90e50c661eac37d8afd0b5e231a46dd4d1172123369d082a6916f2d2445b88cc839b03240e648c7a57630920e6c56311a60aec2b18743224e1eac3b585af03990aee15d88c7139d07365e58b911692309411f81cc91a71d0c60a8c37169e2e5c61489dd057616bc58a48cd8b5e213a191c323139d231e24b84911815230630291e4917735ac409477b8ede1dec97548b7933212445a24563902e158c5bd48b18b5e229e2d48c34914301fc8204779816208e2370c5fb0bfe51e2191c9dd088627420f6c16d246e088c3bc86e10645002e00581ec910f002c72e487780163e8a437c00b1c5d21ae0058d6e90af002c6b9484b80163a5241fc00b1c5920f6005909e9073002c7d648358016495a419c00b1e8920be00593a49053002c68b482780163f5a412c00b2389207e005890e8d43002c35048198016535a40ac00b27d520360059108900f002c9964805801651923fcc00b284d1fce00593668fd7002c69d47e780164f821efc00b07bd1f8600593de8fb3002c95447d780164c823dfc00b22b51e860058ba68f37002c67d478d801646823b3c00b21151cb60058d388ce7002c33946f3801640da361c00b204118b60059024812b002c04a43e180160f82010c00b0041183e00590048bd304ec91d459b8c1e110c867456b900a26f41498aca8ac70a2414689bc88b3125c24989d4880316e442e43d3848647aa1b8d26718550aee24789d281bb037491c4257a6de42a212ac6810b5e52dc2e8422d845629a20e6c2890f561bec95d827281bb03743bc41a1844e286a0cdd19926d24d1201ec02701421e8201bc5b52095006613d80fc802f1054a64400b802e1e6c00b800b006e0064234930a8017002c00b803704a2095424f856b2872158a01bc0170f3600dc2348019211e005c12a943f0ac500de00b879b04aa158c00c908f209e00dc252819a806f005c12a8563007a00dc91a858d0a5a233ca1c419b8032005c685908f122a05aca2a8910811b0b2c174404187de42d201dc1790b6e21da01cc66d10ad005e01d93dd0076005c41f8041011a158c1ea8823104e113401c845f1052183c8ae84a509ad00e601e8039006e0dcc07282e502723b82046c56307aa00e401b856706ce06840728823104e04e4226927e80831d9c0204017807a00dc020819b002e11941ba4017833600ec00b883300321e34045c5b50de1005e01d808b0336159c00c866d0f1a005c28d85af093a197c41c85b90a1620540bd8d61011a073480d41a18c12483c046419b806e00f402081a106ea159c2b1808b007600e4413844d092603940cd8139249208b424f808d21050686020845f007620a4045860f00820684172843d0ac600ec41188270d861d043d9862d05ea15dc41941a1887a022c020803d006e0dc422f819b8ace158c01d88271052183c31687ab0e7628aa046c6111031022e01d883e8113196c1634041a7ba00ee02088eb0076010400c814b0f7e497a01dc0410ac6) (q (ReplayFast.packedGroup 6 0x1ec71783e1056650f472942b380f638bc1f08633109e1ed42d5870f16722dac15989a280f738bc1f0897f00f6265c2268b370522268203dc62b0c661eac4cb87a9201201ec4ca899d05224bec1f88d8f133d26761228d030c8e4bec1f6882f23462cea03dc6330f56265c51b829100f6267251bc07b1665266e2d49130932f2cc4148899a932b265451b48cb91962aca4bfc97f132d394e9728b56916f22dc24984971409391e2d88e3a9c7f017402c91e09c770f846dd4e378ee21cec40d851e9c5f18441f0900b0c5d38b680491889c5748e40b5905e9c530fd4a5141f780ba01640fb4df9892e37e2569c82f0b29240e56982891205389e05483da82d305e48ef85b5048a484440682f3004206fc37281f702d202c4a374e258bfa091c29a8e1f85e6008270ec5b508ca240417a931907c63a7ca3686e306dd386e05280429bf7476481d81f89bf3123c4e142f182f2477c908825105e21f9a1f4c3e9097219f26fbc50b0ee21e7c91c823d24d1379612681bf1bbf4b141424ddb85e61f9a3dfcb450d861efa66bc47d0262442a29bc5b5244e14da569ccd715a52a7e2d78a9e9bab07ac86e4a319462201c4b34db78456287a6d6c7e704a1368685e815f21b9364e0cf8f309b1f19bc9bf4d7f8b763e5a6bec3251b9d26561488289132925fe148828f12fd35ee2d694d29637089c58d4b7381322dca35cc2050d711bee31586fa884f18942134b218c262c82352c0a90d4935ce05090748f7f2d143df4ba78b122e9a00cc12f003135be16a83fa9adb126c9c44b458a262d126adc6031cad059e13b8166928309744a0482780be209a665c27b199520e6312883899a716a48f148059a0620125bfc57b251d2dce015944c96b317ec99a4b218af64512575c11d1ab52b1e09b90929553126ca5646a5876a1a92524c5af28b1290e12193fa8aeb15d4153445188a22baa40ccfab103126e62d785a916e5250e7ba8f81063e3e3a228d3e32936114457844479286113422389de936326c4149828b137126c6563828d132124468a489111361265e4cb8293155128e65678293138128de590828d132d26c68a48b7e935b26b456c8293139526b61478291132125e62f886e0928f18942fe89470fcd25662fe85f30bfe0b8c8ba8564928f0c3c2b248c78c8a47241fa882e916f316424a89e890bf217c24b848f133d217e5a9849113351ba619990008c1f125c4e0456f934e125c5ad4443955a523c4bf43e187c2110c2b3803a8887110c307856f052625e2307ccd307c115be2b78583144d08a61148ff487c3160c2bb860f088626b420d862b2916231c14883e114b5183e315948b0b0615dc2218a950b0615dc20d80150ace231c1468293149228943238245116e2d64307882f158a2a0a221c41b0ade160c22186e91471110e4a3844310be527a36ec51706120bbc1fc94968887527c4ac89470b0615dc4d6841b116e0f8422186dd14b52566a468947928e160c37489791362523c3e691888c1f007c16d860e928f26b42b38901148605e485543f387e612a47ea48d38c4a44aa374c9ad1202106c4d6894707c2160c2bb8a7712ee28dc4698a5b092e4a7436eca830dd21b7451246e98c221ba21f0c465002a159c0a58039039a081c6b680e51a76033c1f089589adb00e40e68207029600542b38cfd04a200346b6804b06121bcc11b4d6d8abe1b4408b85029a77250407246dd8ace106c4d6830b03e2119400a86dd04a205cc06b883e8dbb159c4d6830b0db9251e4d68901128d33f600a85671a75251e4a3841b0b0615dc54a8a9f116e28dc2268cfc9a7707c418487e6856704ec15949798ade160c4bc4d398cda44e21c0c49b0b720ebc1d2806b07021fac40c4947935a251c480857711c5345e4cd84431339279e4f38493092e280a4f3cc57092a279a67ec61123e909c6146827090bf160c2bb885f116d33eea67809499eb437441682aa8d373d8c7b08f671cf61a6c7044cf3889a111c6234c6d81ea31b424285ff050131b607a848696b3091446d4a1998da128c94449c9a8da4c224b5ca1912d60a3c4b2498f96b2263c14789c896b30a441498ad6934b2cec5ac8807134933b65b6844d16b1339609780f699af0a2c5c14cd3920226b2668c137026610e2664c997092e2cc2548ca9116aa12544cd4c17a686183a5d3c6251e9d238ea6d88e318a9208e60b882314e926b65d389ac805b00b46bd8dd5066a377a658d3e51b920cc47bd4ba7974e32c40bb8511002a159c5a280209963106c6588ba6996b16d48484cb18ace4cec00a8251242a07c2634d151055930962d485b115d1305e24b849312e9286614982911431302e047829927752a4624b92e0949b2a64526897b0cea2a425d3c62b01911576419855c973b07c418787e6971703841614b4585e6538a521c56f14852c560c5826695fb144490682d12629171e24a85c694e316dc8614a438b5216c458d49b18ade29e24c0c14b039a19ce16184ff0ce614124a3c5831361106e4c089ad08360bd44a349d3840a3c9a4a3c981135a106c2b38947215526c62b78a97092629e24a3c5670836538c2898946935b16047e549ab8b062436676890c9303106c28880150ace16d4a71924705e61b0a49eca4b1279256622b933c854303341508264928f00543614943a596278a3f9c6c30a261fca49dd1611509) (ReplayFast.packedGroup 6 0x4a1a39fc8cd190a1cfc3bac3e719491d961498c67092e42d239fc8fd18cd138624b828d2169018e25f8063087a13844b18a13187a319c932849708823294642814b039a00e410c82070eca18b43ba873f0f7d1dd681e94608e7f258c39f86470c8a266a3b2cc3d088232149328ca512c610f46558fdd04220b9c7188e37195a1e443e688390bae2de41ea93ad2135138621e866b211e429c492843b068f0d1c60f8c13087e30ba21dc14b1a7600e21a3c34724ee110463b4347a3363162031c03b187a10ec03189971f29018e21d8d4f0076018c5098c6712c6159c1a3862d09c2073401c8207101a4fd439fc5950c4a20bc8fc824518d2251a1a3c5670876353c01d80631426319c24b8c8507de13841a383fe89c31bc424b8607187a32941ec83f1163e0a4c8b68225154d10ee01d80630876258c3df443b8076018c5098c67092e181c2708c3d08b632941ec89630c5a1bc42ca85110c4a116c652896301c603643538601048a1f9c5e0830f051a3c6421d46f187e24c1a270c0630076284c6338c8508d60fbc24b80e307fe1a9c1a3c73d0cda125c3038b29163e12749194063807608449dc803b187a284c633849704223f746558e050eca0b9c2cb8d531eea018c22d8ca507b2147c7c79405020e1382031cc3d18ce32ac17382111fba125c642846b24fa1bc439f85b90eea2c7c292816d154d00ee847866b068e1664827846701c2038c06c8b8b058e081c2ee8063007608dc04080bf122a0c64658825a8bbb307c60988fd185d018e1a3859900c616147f140638cd60d1c82784e901c20b1c10c8467116e17b42cc880b211e17740318a0a868f0d1c6858d7e920f3dc4483919e924b037c8e949079986524c3c9cdcb064a3df21a3d08f08ce22dc1a38793185e307c6098c350b5e232e1f78ac52169177645b874718ee316465085dd19391e4e1a3863708ce159c33587931ac2090c07080d904d60b1c34f821903de22dc33584a118b2249464e4793868e159c3c9487385ce4dc493e479388ce19ac07080e3058e1a9c10c88b7211e018c50289f311fa27a2031d08f00c6169c3c987471531018e847866b094231dc62c8b6f193a16bc173927d0e7e1ce484887750df2322c292816b20be018c5dc44a1a11e19ac1ec87470b5e317c63e90911456324439d84a122bd1e4e84785a70cba1d1c63b8c59193a0b9c93e873f08021dd44398b108e8f0f642eb87910f1e40248908c471cee31f21a3c6370ace19ac2c38747068e2d3461c913f14d91d1e6b0824302ee03645c593f904d50d1e2c38467116e159c847866b1196269c50289f313d225ec507861d07b20bec1a382e5242226442da90910b6208944fe85d709421e4c3a38418919716d43358b8b01c20b1c10380e30b0e119c45b8567211e232c54c8a7b15462a1c1ec82fb133a0d1c1729168919719ac5c580e1058e081c2c3921d08ce423c465890707b232845b782fb03020fc477b823701020c62483c66b1716038416382070b0e038c847899d04a2417c8b48247120e387a4cec5870c6e093c296852702ee05e403682371e4e383403c807d01023dbc6e48eb101fe21bc07c8319064a3a32465c5671195266e5e092c119d1265e2c28aa6932b3e3c6e4833d1edd25fe28f8c9c924b22dc2d782e726fe147c485905f226605ac9b8490b924a0a34502890b13f924965dc8bb11217128c8bb451f8c0e1e943ba82e70a3e17948b348cb96c644fc64044bf980e232c21e890b15c2300c2dd897f17f212fc5f3843f17b912fe5fc89252996196c5ff8a5f1642134426784a31d723e445f880bd097d25fe5708c030cd2492c31f8b3d0be6297c0c08f0324360942485c8cb179e242c5fc844b17b9242e4318be708822f72465c8cb119b11a45708d7e9197232c33484670c7e187c6bf48cb979e272c5fc849507b2232c5ff8a5f0b0a0fc45ee89ad15b2181c11285b122d9232e5e78bf926fa2f7240acf690a923daa408c973091e25ba3d4c9bf09222f52307c60f17a5180e3b890c91db64d4c9c0456f919a313424889e4889f280c2488c88889309246b687e088872afc419881488671294621407b9c5e01ec2b7807b1c5e10cc4d383e10c06449c3da87ad0e1e110c5948ab488872cf40b48b2b228208ac51d44339c5e01ec2b7807b1c5e182c59e89a705220f844dc913080f738bc1f0807b0886112422d88cb0c96122c227885f0c8a12d482983f5070610cc1bb87a90a221894a2f47a98c164a64864890b134918361fb8ad31689113e4658e2f00f611241f0845b07c6217c25a84fd027233243278d848893110c03d8e2f11960f842278e1d19921ea455684490c19113e664864b0c16484431782f50f562044518897f089e36da4bfcdb708932d442248b409197110c71783e1119625fc2d48dba919705a4305899513351ea624b8d171b6e259a306c227143d110e717860d08862d5c24b89a2888738bc3068cc90c96193c1f0860b0c5e1eac3d4844325ce28c23d4c62f0f6216e412a460d9c5e0f8430689b91b751836717860d16720a444d1460d8c9a38bc1f0850b132a09143059269203501ee7178a9100f50fc68ef82b382f248446ed825080f738bc1f0862b00f60fc44bf82b316e22404676860d226216b446542b39c5e0f8403d83f112fe0aca1f8c62b02d248444ca82f516e20ace2d4884e80f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152c466cd6b20ba47aa44dc24307a635ac82e46b7810e024c1e083bf075a00840c790d112b21adc24d80f91e35214e2a58d6a8f3f1d3c940479980da05dc42583a68f27165c0bc8f270126081c01c90e68eef081ca5080bf12d208dc7cf937f01f11dd633589248ea3085463442df85be48e239fc2b9131114c60508140805b00b4298471d97460b02378c5fb0be2305a324d2ff074d17861958ff68baf26542eb8343066a370a2ebcdcf066e3dd22e7cc7f0952324a25fccb1097d0c7e429831f242637222dec079010e0faa2cdc5bb0b2a095c7fe422984523ff22b2c4151f0512fe6e78f8f06563e02219c5fd05c5097e0e4823684af16142b88aa483471e4c7b8415382a6052c0e68219034610cc12b8c2113ba305430a84970b52181c3318de10f9a0f5494a8d3909fa2e5c23c899084af052c01c81cd040e12fc0d182571aae022a12bc5a90432095c12f844118fe15e45cc925c897f1b4408b84fc8867054c0d1843d086630844ee8c150c2a0fbc24b889b0cc510ce0a9843d0346073412f80e30d4e022a12fc2191ab6095c12f89f5141a0fbc30a86630af237dc3e6425f892e10cc3bb83ff18fe097c39c44338b5217841f78c7f0af20b9c71b86fc84af16a46308c490af21854324423d892e123c4ff41a3839a492c233903d0875054e0a9878708d6068c6108c31094a3e5c7c9915107a213220d1c5a91bfa1e1c0d18a0718b631e41f78777193e0fc45898a9b05261614112948f164d068e235878707b23e2c49e8f9682a719ac0a987512616342c304816b0b7624940d18f971aaa37442d4823d06e230b44ea94550dfa30ac3b5817905262b8a11ec33b065e3ddc9da8f82834719ac0a9930b0ea2249468585bb209e159c30485ed0b52068c1b88f971aaa16440bc80db047a08642e887911af61dac4e88ac5139d08f616082c7142e41ec50a41a38b524c2c0b5904f0ace19ac1ec81a3089611146229455210e496465a8c088347413c4838f8b07320e5c42e41538cd610f40a98d610486188c405816b01c2038c06c8b8b0ace0b1c2cd86a704d60a6c10c806d02ae46dc2a2854923fa212c56e86011a621a7c1f681ef10ba068c2d48893181a2e3c27089d48347122c0d183d5074d068e2d484bf0bae1e443b8873b2472095c2194153887a054c0d185990b0e159c2d4823d1342278c4f68a010c2e181c1f78df70df908f611e837113a2232c4e7423d87b2173c3c790092242277c9be89ee8347054c2dd81a313aa280c4f189ed0a1a186430383ef05f6355c3ba86fd0f3e3e0c31b823d2325068e2dd8f6b0b76054c33585651a06091482f8299052e038407180d9058e3e7c03680f90b7a1e6475c8dd11c9e3c0c70a8f9d0236068c011871c8acb19ac378873f08fe3e6c7c883d9094a274223fd0e7253e0b1a0a9c66b1716054c2cc85870c3e19ac23f81530b32187c3358ce50a9a1cfc8b980e101c60b1c353896921ce020c41983b1198a153c09e86e109123e6c15d8dd11eee0cdc7c8447f8c8e340c122905f05320a5c69880e110660b1c300806d1f3e40b407c847f07f21bcc79383a68763159485890bb0bfe09420a9c66b0b76054c3ba83b117151dd633584e91f3a17cc12880e101c603641638eb91ba2393c03690bb0142046c70a8f030282008c0d1911a8763054c2dd866b0762340c122905f053203841638f9f0f3203e21d8cd550e7e0c647c18b470b520ec41b894bb171d0ec633580e1058e439c0718f91065637420a9c5bb0cd61dd4681824520be038407180d917160b1c14c8f9f00da42ec81680f90f323e747278f031e463ae46e88e150236068c0a98201130a008c6b483b106323e0a3ccc6370b2205dc293886e8eeb19ac5c586f10b7619ac672873f0eea13a42f9825101c20b1c873806d27b239923bac59101c219ac1f88988863f490418f8dc28e7f024c88b46f18cd62e2c2a6c1370a9a35d225fc7990bad018e25f80630e7e10f446689631426319c3ba892b05e21bc43168aa7163e0a4c112948f0f22265c4ad8cac932f1624185862523da4b62495c7750e7e233450983e7194a32ac6338607092e10f44958997195a16ec2b4899b8b1e3e724cbd05116f23f746338607092e258c18588330c4a265c4cd82bf241203549248437107e055c5ac499b96f23f7485d93bd149652ec10190dd1781265e30b825120be17fc5e092d9051a4e32495cfdd195624ac6569455234605ac3e6905f252a2f02495cfdd1956258c21e830b10662a9c2bd892b16f252d430b93bd0da214fc21c84cf09aa035475a492b9f520344443c18b110d1dd639f88cd18ce321421f8774919b10f446687510be64c2c8538847211e052c0e680390876081c025836904063af42818479026e3c6a466c43d261605ac423858d15c2233465094551939233621e930b02d6211c2c68ae1211e233462f843f18f92336466843f28aa3202466d45518c51cfe46689630e7e117c49582f10c5a2a9c58f82251e72258c553845f1a9e20349fa8b79132e3bf490e8ccd048e20ba4cbc17d03022e9c656492b8e7e117c46689631256052c33681cd0072081c6bf84b9061620e466882ad01f226461228f9f20bd24ae22f89631afe0c2c419892b132e1b444c892cc932f117c7b249919a9e258c2c7830b1066189449586d1277a42c4a5a92f7106924ae7c9892b07ea) (ReplayFast.packedGroup 6 0x3b3408e83b700a207fc019819689433bdc1958efa88770aec7c9402d805a040a1d8cfcd1f8a0d0c6ec4347a9ca13a2160c2c11b7a36940cf8edc85833bbc4568ed2857b2a5c49d8a7884c7524c4298d9e84234164300883d0a2605ea0eac52d10e5065e04d90d682a73b446ff81d51dd503c65268a3a806f3cfc0cf8dd0802f00dc00b8063a07a073200bc0370eea005c1a3846b00c640f4026807f010202e42e0822880c700dc4c280370eea165c8ec8925198614ac29690ac80774f0c6428c67088230f201bc037002e00ec0318197068e03c46b0825120be1e7c2fe824703ae077413181530422485429941dd8a6e165a0cbc66d039a00e40a5843b040e0a7411b8079010240c43398499099503c6031803b006e005c45b80f1032e093c0ee81770b7a0b0426f82bd264a4ed4a7142c193b6307c5368ae9184a2d3461e82930c3a44ba15ec511068e32f426f88cd0ab21554a7182d120ba4caa0eec0370076065c3cf80f100c6005c1088262832f03c400b834700c600dc0cb82bd07c2077215ec59b1879065e00b8063048603c401b8347197a00ec313819702ee14442de8ab9119a0fb443b84df0f72276c6098c2509c22e520cbc2111f2903c601b803b00c6165c2ca80f10f3e14b429581770ace005c1a38cbd116e1d440cb82bd0d6e233c60f8c1303a630f20cbc0630b2a165c0bb8037002e0d1c65e8751032e00ec29688b705821e4c4678c1f182630944658c2e832f00dc01d80630b2e1654078879f0a5a14ac0bb801705721adc1a38cbd0ea2233c2ee40f18a4e05dc2b38017068e32f4121862715720fb443b87b9136203c44ce8799057d03c645b80f118ce2bdc42740f187fe42d43a085b1260e1ecc9278b0280c7005c157862b00c500ee01b8017007603c46b0843b07e2165c1088196832734ec16140f181e200dc01d801702f208442cb87630db2064a0eec5bb1ff9064e2dd82110b2e0d1c7fe40f1806e00ec00b81790422165c13180e502e6072c078843b1a764a040ee912d010601b40f790bb0de6157c4ca40f18a7200dc00b82110b2e098c1278763055e189c425889b1a6203c49e1806281e337bc7668fdf1fda4eac7e6403ba616413c68581790b2100de21e8017006e3584128905f048e1d9407881d7242a00ec0a9c5f309d207c40c9819d154e25ec53d8a3b150e0f843089364807700dc128905f1ac203c40eb8765242a17cc2fc803b08d6165433683b081e31d9401b8d61087a005c0a9856701e2276c60f8c13169a125c1f7861d0d061d1c61e4153806e09442fe94a50b3103c612882470bfa17e482f8d610942054c294846b01e221723b2c03720be1d940708d61007611ac33689888ecb00dc12885fd20be358400b8e030b32165c250874788ce17722ccc03704a217cc00b84e90ec9128607085f30bf217fc2b385910b2e4a14a5580e10cd60b1c10c9285002e119c45b843d0a9a0ec466284890b3216bc64e85a70941166645b874718b23274485897e806f005c01b85990eee21cc0bb892b11d22d14010492b806e1ddc2cc803b08d6073401c8207046e020405f813d097d21ce3a482f68eef166400b817900761d9623582110cda268201dc43d002e00ea2ccc037002e0abc296947f00c500de21e8017006e166431583e108d6073401c82070eca08dc05f85d713b6307c6098497252d1d962cc862b08d619b401b83e113410fce14683f28b3310f400b88730b32284c6428c67260e2c7c1f787648b3300dc00b866b08ce202c2cc84e90be603845c582c7040e08dc3bb85dd01020c64016487382d6005c0bc892b142630f46428c6719563f74108849710e524ae01b80170cd6119c40584e90be603845c582c700da1ddc2ee8de9005900de495862b28fe11ac0e6806d0f2600da427c2951362213a483c0d904d51d461278906876303845c582c7040e0ab43a883b1010620ca495c017055e018a1d0c2d109bd054e70185b7218603c61d09422802f054c078801707c218ac81e81cd032d005e078898502a651fc078862b207a0034296804d198605e40bb81cd23b251dc492859500fe01f404090d10f0e11ac15f865312561324156824501a6241c7008e491f26383c7be8f8b002e3dc2078c0f102a618ac29b86fb02a507760e682bf08d634ea078c15303ba26944d683e10ec6022c07849bf937e13f22dec5bd0f7d26b64e5814b13591ade0a390ed0296050c35b929e939726940ee817902a618ac4d681cd00721e4c1038d3909fa08dc4dfc4990cf91e7e69d879f057d26b60a9862b0f0e40323ccc5950f0e32f429687930f3126960ee817902a618ac23581cd0072081c11b89a507c2292c7ce49a78b763e724d2c1dd02f2054c315846b039a01b401c8207046e02fc295852d209507760a983e10c5651fc0ee82638296065a0eec15307c251fc3b189a701ca26b40e680390876081c13189a502f608dc00f9059017e077469c49ad934e054ca3f80f187c218ac07849958f0e388c6f791471329269e0a983e1087a42ca4d2c66d07c251fc4d0c763202d054e1578152933b035444c455f85a60b441d5893d0abd265e0f2931c932b1e1c2358fcd1c4637bca1893791fe638644c8c3c121cd26166b0895ba0be037c026895980fe01f405b82ad057d24ae1218ab901ae2b9229bc251048e417c6b0853707e20bcc0eb8020920f)) (q (ReplayFast.packedGroup 6 0x24c37b43e993064b548dc87a8846f46fc1f482368f534a84132479fa28e34623ccc36108d508e61038238838307043ef477f9ac21dfa3c9c18b23224b6c99880cd22311dfe2da807b002e0bd48b446d3a8263b7a2cfc6d30b3d1dee3ec83ae8eef16a454f416382c6203404281908eeb2034437437581be0dd23b2c07d1d7d16f640c82ef0b791d8e14892d08da708ac36941df844a077a3a8c5b10bc11d1e2bd86108e7f1dec91c471d848a377a37dca7d0af63182369c22515b51ade0c08bae8d37293c2bd8bbc8d071624a53467382da08a2324d2c718b118ce6428ca5087e319a314c8110922125c5394611921a2a6c544843f14f9183650389eb087e27d22f0c2251dc5147e2bc851e8b83284c24a8ca489d313a44e6828d171116f62dc8d0321ba206442281bd0fb243a22cdc5a91fb9166663384971425157e5068495193d155e9c787a28aa7444c91c453790d606d499845339892319417d8c148a471814291450598fe31845158c9e87630ec465545019906319421f8ca289d30a4414489ba804b00946d944e1893e4c9a26fc3d50c0511fe23f849709222bba23fc987091e262a14ec29d08fe2b6a257d2f9038a03e223fc29d0efd071604781c5105911661408479230510ce8688cf4885f301c1488a1288574f5c94043b1977a06c458c43ada57e0eb21d0cd6b20ba4dd219cce871c8239ec060869a865b024c959431187ee4b8a186c51709be156a171c5f10bde0b8a163c5ff0865029ea5f94bd298101c6038832d058e3f1c1938fbe80e301c40538fc506523eea163c33306423f6211ec23d18a612444f542bf9bf21ea215cc86903622292156c65b0c7d0a76149828f1399092e2d791b08453181482d4197963e0a4c50940639ada126c76c8020805b24cc15f4017805a065c0318016832f00b43298924802f00b400b819703bb35840068fa8832f00b400b81970eea0774a3b804d02ee01e44ac8021048a18320cbc02d002e0abc125877523b203242cb89250cb2196c14e816b207a00340b99477009a07d415f8079017225648168021048a035c22c80e304520ab42158cdf032e3e3c1998f74855b020403e8597019210e436991f112850a768ec903d03f1092e01686e303ba013449280b90cb2196c43983ae84531bec61d9455186d08466b5843683bb256c01640cb87420ce2016c017005a218c10885f904a208a40ee82110bf2094432b802d0cda005c270871d263e46fc0658d470d66436414e829b13a61f1428040cb8bda17dc33680cb058645cc66041dd842217e41288017005a218c0ee822982f208a20eec2110bf20944016866d09c20772065c0d501950846016814b042200b400b845b28c1084601686d9005a073415684e9005a005c127824b040e0ae411b807d017e0b1c316845b01ca40c42178210858f4274336845b07623c6a156c02d0cda405c01681cd20be00b4336873f049700e4016c6a7005908a62cb850483bb351c5d190bb0d6500b600b908f005a35840ee817902e616e400b8629048634c4114824b281908a602c8229239d092e12193990041077600b802d1ac20774a06422980be01e40438daf074d077601682431ac2005c0ee85b5157214440bb88270abe473c1fa805d00b201e40428087002a340c8df865b1b5e170416383a701c20754257822908a238841a08dbf10e2361a0eec2431ac2005c34f817b0b2e4b6c477824a83af155c90c89ba81e300dc781402d805a03c40ee81d7135e0f04262831083af1654186921b105626bc0eb82ad05a21b0c66f42ad874e0ab40bc8df309c10ab61568532861b16544d781d7002e417c12885fd048e4854a71802102060c34156831188fe0fac32c865b01660eb2156c3390b7a038404441dd81e207740ebc05d00b2340c0eb91f70b35077600b802d061e0c4407881dd049e157c66f8537294211fc1f5929f0cb601fc15f82ad0de605ec83f88c701f114de127830f0de6165c34f817b1056057429988bf0671077600b830f1b5903c601689910aa607744d780f100da14dc1d3455380b2017c68181d7074e477c66f453785a2337c18a8179263d03c62ca89af002e417c12885990bfe091c90a8aa90f7e27dc01080c90a660c3487385bd067214dc32d80e1206a154c078860b0c6616a47e88df50f62439419b86811b19077601680170c4a0c4418790e71b5a01b412781dd02f234c46f441dd849e01b418890e70c4a0774439882f074e0fd483c45dd8a5a164a0eec24f0c5a0842016c02d03ba16543df802d03ba07c22a9ca7d15364df455041f18b2a03244d341c99fce17846fa402d803a01e40438d0303ae477c0e4859705ee00b20eec0170c4a07742ee817702ba055c2a941dd84a207740f845dd849e15622dec3a5074e19642dc864919e1166e68181d70b72473a257c8ed111e1fc446e84af11ad1666128819d048e333229dc30f03e11416064876287430e8417b43b18a0a13f425e949c867314ec1d8834506720cfc6eb4561917e15822afc1770ab31164010453b876214de29b833b066637b229bcddd06823f1a10bc217012914ce37d8a6e8a530f041f543b1876214a419a83371bdd14a66f5833d1fe512862508da689d3340c0eb44e180da33c226fc5f105c50a6614c92088877130421d41a39d82068a265cf030a763e0a0cbcff9265e388c7ab8ff31e1e) (ReplayFast.packedGroup 6 0x2ac0ff8cc11e1a1cb465b8121197d1a8e0bc86e50d661a8c6ab4a118b1a005a016c02d14222aa45df8169153d284665485af005a30145088c65092e181c148942b154916ae0168c051422328c6328607052232b42d592d0953f284454f849718c92a7e54f8b1c955b181c8114a9f805a301454f8060955328440168c0505122a94891870718ca2aa4a4746fd812a03e4a14458f8b52185c2519086805b163c0168bbf048a1bf41c6c17904a100b637e858f153e16dc508838d051a00b45bb8983155316a46564a9f8c0e31922c7c02d195232b42d58b77154a522c2c785bb0c2e198c7db91030fa24a4c340943b1e291bf6508886b19462c740168b7718ca181c30b85b129a61bf24c1c61723b91ece24c84b50f650e3624a8491194611cc64b402d9ac200b46568955177e0e3458e81b10b763c8a1c6c1790b76163c1c6402d92aa45c46b08159132e4fb40164955852a260c6b091b9132e00b226bca9f152a25dc24a8a83094a44843e787d315521eb43b48a5b09ae0f645348aad153a3c84550895508d24562556c495094a44843e9876909ae0f6453487cf0f5a2b845564a9f952a2a7c5414aa995062a545548976955b4ad45504aa98fa61da42529425153f10fc53b4a998b52421a2b2cf9b0aca393a543c5350caa180253dcf671ebe102c7b249ad848a26b2109c549042646b243ac68d26f112c6258887494cb102c5324a798c9a171e2e38e4a94cb0c8499f871f0e9a115252fc2cd22c647cc0324a4d9f2237441958f82901b2034a714a4b880e290623684c0947703fc7094a37802e01ea29dc01d0a7615624f2c46113c928c630f931a930f16c49ab4985895208e246ac4612382194c6b0824315da4e64379478f8c3e164236dc61f130d1786a2491208a4305e43bf4239802e2f14532823902e2307211cc985047214845a1423984722e3414491890faa1c3c8918a64847308e486e905f14ca265c36d423984721484157832d22e5148653285e1183616bc2bd822b0ba21e443c787712012198c2ef92e90a411d462d9857b26ad178646a85e1002e29945e28a3115be088c2979437184114be12186270a22161c11a8d611a5a261c0bb8ab90cb221bc6b7852e8bc328c42f087511842261456f8a65044a187c5a1828f0b6218f43348c190c2e524491184d31bc11d465188adf28ea29942c187508bc328c456f85b10ace161c5328c2128ea1782518c179294e161c3bf8c208afb16a41f093168473005c5328bc50afa2d0c11c8adf142f462490f93328afb005c5e28a65183e285c2be858718364ba49c8457d94ca30842be943715bd28969749238942f005c5e28a6504563cfc7ce82350af6529c60d423994ca005c5a1807b18422894a538c1b0af6005c5e28a650456285c7ad93b70471289600b8bc514ca159c2c38c1b0b5e08ac85b91888afb005c03d862b1ac205e46108a65183615f489387b10d0216bc2c185d10456261600b8bc48c1b261452d822515a9111e223860c83330284024418794a64e8c520416f8cb242b20a8c15102de06640c34a1f886e10e41fa906e942f15ec7db4a1585763e62507cdc71b9a11bc6cd4a0b992e2da40c08a928aaf16bc2ab4a058d06005a501c885296527ce149892a93d33314a4993b5074927564ea93a71a012796310864084bf151c8ce4091812201f40478d5f06ce097a04ec09d272d277e361824f062127561d987c693a7204412842a384f203f20d3d0eb21be10541de81a70545274601380432862028474e49cba6ee4162258ce51096107be0f7823488b3126422c84fd235e503a4e4ca5119b229aa4d8c669202d26b613f820719e9269e302860714ed269624b91b0934301f4830499d8b6a40520cdca510336286a4cacf9f22850f161e285c293233bdc1de8efe931b106c15342b98572258a4c4d119228607d24c3c5870c7926161158227144925fe0bc8d6092b746e49fc827e92b3081c6af45158b6e14540ba853492ab191424d8400928706bc70b42b78c260ada49dc90107c64c642da82f51392412a485c383121524962d88573124924ce2c6911c925716c4492d1bd26ad243617987e092170fe4874849b280e120247dca61052225f2452c017114a1982477c97d051a293a476c5672916109c06448e98af625f2278c4a307ca03b478f43e9852a0fa431384f091bb429c46bc469002d223e121888f103908a614882288bcb459c2f288c08927124c57884971319210e2d788429197090c3118abd120d21a63268868917f23f45f248ad8c2a4072440c6050b5e186243fc8812689147e2d7851e8c33186496e4493892621fa452c0d10d2220fc0c58ae49137191447d442781a20c2c348913707ea38d48c78426910f116c06886910616221c572488fa17209aa43bc01d05ee5082150c2a1019a09949e580e481974764065464999e6192226fc6630a7e137c3e642c3a1aa0b0a422d31f206919ce2d9867287cb03b461143dd8aee0a9a1c0cd03002e16e41c08d03048a005c1ee83e50fd6211467d4381a9120e02438c711230921ae1f3801690d33c4c9a8876e83c705b40f14853848633f2408c2451021213e2ff88768b8f18542e3403d805e00f2413c28927a5206614890808d5b35dc356481180b652523f8c61512a91f1600b8cfd04a11ece336845b25ad1b860408a4b0dc11ea604f8e328def))) (q (q (ReplayFast.packedGroup 6 0x7447688eeb041e3c0a01ac07d00fe020404e8efb09a63a6c3b38dff016a369c011802f01763bb42678efd076e02fc04b87970d324434346837d269e009410f822f094e35e41818ef50a7214b41b0859080333bfc00c8ef7008a37fc01a8e9b016a369c01180bb1dda3c0c04e8efb076e02fc04b83db19f21cc46dc86970f2e072c0e88822806b014401a809d1df60edc05f809700d22bac8c240699e06027477d83b70146369c05b8eed03fa3bcc77584930e621a5c04b807f12423b440ac90d1261e072c13d854700d101ae05f8874808b006477b8eff008a3be40578e9b01623bb401a809d1df63bfc1db80bf012e0f6c6cc873103fa1ca47798eeb283a469473a40259b4e36e40128ed0808b027477d83b7017e025c691809d1df60edc05f8097008a0f6a025c0091b2d01160578e9b015a369c04e8efb017e025c00180b11dda07f47758f03015a369c04e80451df5006600c8424808b01ac1ca820f1dea36e40224019817e006434c868d024e3bb405b86b280333bfc02580191df20b6403c80a31b4e02dc77681fd1dd6248476881590041028e04e8efb076e02fc04b8d230145151e07f8e74814702fc9bc4019813a3bec1db80bf09261ccc398868d0e2e1ca434b80191dda02c405b86b31bfd006604e8efb03fa3bcc77580a31bfe248476881590032151c77a40199a0211b423780191ce9151e03c82d100410df67a0934e814702fc0568da706fa028c780437d9e0602fc04e8efb0ace23c477a8027008a0b341be82eb034a1cfa249c0bf013a3bec04b83da8097012c212cdff0162049c7764003805e1ccc397868d15d6000c0214127813a3bec2e68f031e02151c47c404b813a3bec77f83b7017e025c028804b1c7200c409190388097027477d8eff076e025c040807f00f2012c74d80b5024e369c017849319aa39d47798da700463bb405f809726f21a2c34b86a28097014404e8efb1dfe0edc05f807f084a101c2498aeb005e00046d380b71dda012c77c87a90396076c0e88ed121a23baa025c02f1b4e012c6624493817e027477d80972309109677f811d00a2027477d83b7017e025c81c8139017e02740178da70096234446c842509f902fe04e8efb017e3bf41998327067e3bd477b8f0111e23c0a1d7c88b1df102fe04e8efb017e3c041a18da7016e0d162e68eec817f02fc04e80811e06151c07183ae818b0cdc0718da6817f027407184a0813b025c68780bf016602f405c8eed1bfe3a6c6d38051004600bc781809d16fa010c68c8ed1063a1e641a28f4127fa031477b88910bea3c2c34b8eeb071207f477c83b9229d031678180bf1dda02e46d380b31bfe027468c8f410046025c021831d16fa3b4403c8d0f04be151c78685950b220b744ef409d9e0602e46d380bd1d3602cc6ff80bf1dda025c040807f00f2343c345868d0d2e22dc18e8799068a3bf43d6809d018a3bd419e8f010a8e16fa062c4c505a23d0c4788555018a107441e409d9b4e00bc0118ef711222644198809d1e023bac32b852d092642723d6cda70046232c77b889106623c0449080671da2072c0e8852d0f59232e1a28efd063a495420f8ef504be0cf4780434586760d141978ef51e0223c477b4799823a046c3cc8eff1c723bf419d832f1dea348477b48b78d161a5c78180b91b4e02cc6ff80bf10ba3bb2445c0ff1cfe39d242ec1b31242072c0e88ed11047083c77547ada13a3baa3d3c4d11dfd1e6608e811b1dfe3bcc71c842112251de64898ef28dd3069c35cc0d91c711ace9bc8da68d47019c0e891a51dd5195e4908ed08beb008c7a0852d05ee1d24249c1cb00cd112607f846d080303e473a43af9b4e3bec25083371aba3bd21b8c6050b5e1eea19cc3b5014a0f6c399910d0d1a364217fc58705fd0b0630d922083ff240400b40dd844a05b42bd80dc83f3481c00b417582ea238c1ee8dfd13ee191424588b703f22714200849310461d442bd8a0282eb07fc2da848b02ea37f44fb864510b905d60ba8a910c2e198c0ba8a910f9e1eb48f7882283ff27140fcc1751522185c3278823045648820bac1f91bfa05d419c882282eb07e46fe841b0c9605d44718d6102d6182c80d850b116d05d6411862703f237f420d89f7091616d46c589010a2207fc10c8225092611244378f1d0a2a05d40c594150f321e1c6fd82c0867315d44f341ff8c964c5a0fcc823067237c44e2822b03f2238c2bd8623091607fc31e8f3d0cb21ae46af877929b222da19cc82303f2238c0ff858b0672005c4118493044a07e4471816d06e215ec4e282351dae1d2417b8f3311961ba479c433983f2238c41189f70c8a122c20089c50672092445b926927210ce624589f70b7207e4471882303fe162c43b8d6d11bd07fe4fb86450916279c0ff8493080205c44e241ff8efa279a0fcc823091627dc32285b510ba362c0fc81ff05ff16d4311864507222404288890d0c0221bc17f91a683ff271411589e70ae63e748b58f3c83f3122c4fb86450b6a21744e2858702e2279a0f3c6230c7a222c85441218b524412055d1bb067100ce2fa803302f25292019c6570c8e16dc351803302ea14b40f4930f075e330c66040338c8e1a8c8b88cdd18de17e42fa85ed0bee16dc54382f505e637ec3d380330d6607e2019c64722e232bc019805d072a01ac1cd81e71a8e32e465d8cb30766) (ReplayFast.packedGroup 6 0xb940ba849f02b63bec19382390822103c2048e3901aa3a6c26a8c0d1186100a0adc3c3280e4f3409a892880ef03cc77b807707320e5c02580d91c72038c6d3846b1a1e056c77f841504720cc40d68f0082b701dc000904280ef012c0708e9b01b238e40718da708d603cc77b8efb1ae6105477f807705ee0b5416987211a6604c426483d11e0501de77d846b00ee161c08c40779e0217347768f030412441a025c04b01c6012c20380f31dee369c03b8efb08c202ec093c0e11d3502ee6d3839b1bfe0e2477c801906623c041dc82cf017638f418240bb9b4e0264011871b0d2e1e5c03281cb01fe07544e98e7480ef012c20380f31dee01dc74d8d730d7101de070804b880e03cc77b8efd0162369c0939065027e3bec0258e9b000202ec03b404b876a0cbc3528733221a1a3402582fc827f0e6c1c48dff00523be2093c68f065e0de49bc8efb073637fa08cc5bb1e05041e11c832f006903ce08380f319bd041e1688cdf00360174043801524023bac1898f010b0e005c1f88d031f5201ec15c40f385a202fe3f386c304a102ee00b911481630004026404586f201148328e9b015b05fc8d78e74813b035474d40779cea03540bf8e3880e70e9c36b86e280d73bdc1668cc51df100d60268da680530cbc00cc07326f1001e1db8f030ff23bfa000c0291bfe02b46d3802f01623bb40008eff006a3a6c08e809d1df6134c00383b7003202fc04b807d00ee3bac03581e91b720664344868f1de61b3415181411cea088466a4077805e047426983b700ee4e5c366868d028208ac0cc406b803201fc0b281c304ee3bca014c0011dfe00d474d811d013a3bec26983b7017e025c1ed87350d9a04fc01a80291d3500d600c824f00fa01fc04087671bfe02d46d3802301763bb405f80971b723b449a781db0d161a5c0334007800200642ff8dab13420062000c019017e027404b806b02323a6c0b380011dea001c6d389d10d121a3c35586cd024e39d401a813f099a1d9423680f31de603040ad403580d619f40838dff023200640008ef5000e00d405f809d1b4e274434487111df601e42368d011df20b643f3412780023bd405f809d0232001c6d389d10d121c4477d807d024e03e2083c0011dea02fc04e8119000e369c4e886890e223a6c77d807d01fe222c73a8ef901f200962368d00800f046474d801900fa02b46ff800700023bd404e8efb015a37fc00c806b02323a6c0b38f8d0d2a1aac7798941295619f471c86311ce900060128da70002038c77e4029803201f4003c0ff03f900060128da7015a37fc05b8eed003201ac08c8e9b02ce02fc04e8efb012e01f426a802901fe222c73a8ef9020e03dc1d987a904de09f400080070dce3baa014c0251b4e006403581191d36059c04e8efb1a261b3c39b821f00520b443528ef6843f027477d81191d36006403581671a261b2434b80251b4e02b46ff809700c9059e08d8ef302b7250471c4029815a37fc00c85f30bfe01e46878029266e3b42012c119007e056c01280e4808b10446b94025803200fc08c8e9b24aa3bdc02280b11dda00bc0ad8e390236027477d83b5012e009434693971dd6059c7794025807e006404e8efb049e00920adc01900d601f412180d2823301e4040807f0f1a3bb403e87671bfe02d46d380bf26f21a2c34b801900fe06cc49081cb03a23b44775815b048a070a084c51b2129041e00c85fd0be617fc03f81cb03a20462035c09d1df6101c0848ef500d6369ca18868921be43ac6bc8ef7083e10b477e8e39020e3bca107d1af024f11b423e8d011df101ae0848ef5080e006403e80b7015a02d40358eed1bfe3a6c77b842d1c723c0c093869921ee05fc0fed0611ce9049e00c85f3013a3bec7c6902901fe072c0e88e751dd6332c7a3406b82123bd40568dff0056027477d84071af21c6c394869700d504260848ef282331ab47754109813a3bec08c83b51dee10b471c92551dfa3c0c4788f01080e02fc04b81fd1b4e04240838e9b0d6a43dc26a87030d961154774841b04d904662038019013a3bec77981191dfa107c2108ef71c72038c6d3837920ca049a08ccef3023207f621e80190be617fc03c80d7086e0b443eb87e1217d046677984070032027477d8da702123a6c0fe8e3904ba10b477b83790d9a083c08c8e7504f242fa107c4d5012e24b40a041fd813a3bec0848e9b09aa02fc04b8ceb020f042474d811b080e006405f809d1df6025c9c587b702fe094c0028e75170e0abc0834109880e006405f808100fa01fc3b38dff26f21a2487581091c72049e0bf94ab1ce9042600c825d028e4eda083c4d522fa365a00ccf0300321b4477940af87b60ecc1d740a381f23be423683b310e23402046c41101ae38e2035c0ad1bfe02d474d809700fa0194224808c808b37fc6d38023013a3bec1da80bf012e01ac02286990e561ccc1ed84cd0eca11b4046c09700fa01946f183ae80834de434587150d12437c0118d4b205235e40468107021216c40204045880e10846b98e38806b02b46d3809d1df63bdc1da809720fa14e47818d291de5006604e8efb0102343c77f801909a6133c74d8efd01763bb401a8ef7008a0d5c034825f063225e42a1406986ae108c20e88ba808b027477d85cd1e0100d677f807d00fe020404e8efb09a63a6c3b38dff01763bb401a81cb03b6)) (q (ReplayFast.packedGroup 6 0xd7c6d3835b1dfa0c7477c8013025a0e6c6ff8019080e102ca038efe80273be401e800306ba035474d83491dee0d7c6d3835b1dfa0c7473a839b1bfe006407f84070816111c77f911d0855000e77d80131dfa02b426a8e9b01aa38e477d80131dfa000c77f80751dea00f418e81091dee104409383651b4e01141bc846d20ca05fc73a847d0299049e71c80131dfa042401e8efb015a13541ba8e9a82133bec05680131dfa135474d83d700063bfc1e68127080e4f32056c0751dea3bec01e80ad01aa38e408483b507663bdc77c834d00be3c0400383448213000c77f80ad00263bf4084840708223bdc1e693cc821302b40018eff007a0c740938ef70212047c73a91af19ee11b40a6ccff1df1049e0018eff025601d477a8efb007a0004168834d069e0f347808da7002a029404a81fb170a39d4823911503820082084c0131dfa3bec01e831d20d2004434481091c36369a084c0df015b01d477a80131dfa3bec01e831d1d3602a4056834f06ca035c77b8f011c7210441da891f023607ec00886c71dd2173415780af9f7a3bb2008d0df21d60bf400880c6815b3bec74d80a900063bfc009803d063a369c03b8dff26f202b40728693026a1cdc05740b19b3a3be203bc00100b201da056c0a90046346a001cefb076e004c77e84cf00ea3bd401e80031d36035471c81090146103418e80b1015a3bdc1a68f008213103409190eb0eba52bc2598e75020f11b48d740ad814a133c344874b015a0122058c0a5024641a40d3920480073bec00980751dea00f40018efd1c72103409c84cf093e0c74072834f06ca3bdc21c8f01034e2a043a580ad8b061152001cefb01520edc0098efd099e00f418e80d71b4e0f6c08e80a90e661cd4001868d0d9a4de402494870a6237fc10e8ed100da3bb203ac0131dfa3bec01e831d00ea3bfc26783b7015a3a6c0588e3901ae369c062cda3286102c608e80a9076e133c20680b1096611b40608e7519d652ba060c0f9025e3bca058c0a90ec21cd41ed40ad9df601d477f83b700263bf426780d51c72103405681231cea46bc23684b301be1d7c6d3868d286102b603a8eff00263bf477d80d51c7252bc832868f2862028e06f8da680eb01d474d80df002601d474d80d51c723bec6d394310d1243ac388820f1cea05fc203810680eb0b94009803d00ea38e409a80d706de0f3421684c880eb3bec0098efd09aa02a401e831d00ea39d40988cf7014501d60568efb00263bf426a81831bfe01d46d38f031a4a3bca056cefb007a01d46d380c300263bf426a80a9063a000436586c90d9e443487b86970e6e51441ed8ef707660d647818ef91e02017c16c85cd0e5a3bb413283cb026243843a78e75039605fc81484071bfe252c03687c480eb030c0098139004b00fc07240139df600f418e845f01c2038c74d8da700263bdc1a583571dea3c04a1886890e2202b477f802500ea39d2056d4310d261cdc26983b70f8d00961e683a902623be401284c280eb50c434480151dee00bc000805300ea2bac03b8efe80eb50c43498737000207ec03a8ef31c4e134c77f83cd0b91004e0708e9b01b238e40718da71df600f46b984151dfe004c1b08f01002a000403bcf030e5a3bca035cf0105f2369c886868d26f2010c0248dff001220ac0ce87af0996082499140419bfe20ac036819c8027036471c80e11d363bec0718da71ae6105477f83b5015200f422f843d063a00046868ef5004e50c4165907d0d121a2c8758697008237fc0098e7508f20ea436b90ec802735cc2098417005e014c0608ccf0026090428785ea8097419c6bc403d80ee049c03b80e3015a01dc06c8e390162118411c804b1dea101c01e82cb00d500f603b840701c6369c0258ef5004e0284021868b0e2a1a24388843d02ea0ba41f783ff0e721d1401e8ef7198a3be40628e751022042415d83bb1b61042677b8407087a343c77f8419138e11ec30485510a8618ea062c71121d6333c8b1861d083100f603b80e31b4e012c77a80270142010c34487110162069c77f872108da126c6f18ed91df20ea41c18e750042014c060814f007902c60258ef500ee038c6d3802701c23a6c05080d91c7211ac20380ad00861a2487587b70022042405340ad80ee012c77a8001018a22442948efa814f165c0648f0080ef3bf403b804b1dea02c46d3833b015a029c000801718960534081824507ba30c44ee813b1d364454a07414d80ee3bf47d48786815b012c03b8efd02ea343400b921118960184228407780963bd40008077015a056c77d804d020f13042368da728621a243888d011df20f249e693d7099102b603b862b1dfa012c77a8001080e470433590431df60ccc0588da728621a3c3a6845509aa3a6c095814c80ef18ac0008eff00ee470431086590cb619ac01a84071dfe3bf40258ef50002343c013833b020e3a6c05684cf1df60eb4a508718815b3bf477f840700963bd4013833b020e3a6c22a80d50e9638e479690eb0159041e268918b1b2d01de3158efd00963bd408380771d35041e06f80d51b4e38e419d840d047101de0258ef509a2299477b8cc51df20b341dd80771b4e009c19d80a100860aec344846d0e220dea03bc04b1dea035c6638e391df610341998238809700040798ef7009601dc77e81651dfe102c083416580ee012c77e80f31dee) (q (ReplayFast.packedGroup 6 0x646d3937900521a3c203840b08221b3477f8e39078613b409a8e9b0856060c73a805b01ee24247794019807e00bc77b80431df20ee401e8efb073637fc0118efd000613341af80d701be38e474d84110136006411c80ff20a610e425e8400807f00bc77b803d1df6008c77e832f007d010e01e83891df500f60178ef700463bf41da832700861ccc397868d007a3be41ca8dff26f2369c06b80df1c723a6c208811b0021010e0178ef700463bf419383b50006133402380431b4d011e0178ef700463bf419383b507aa000c26680d701be38e469c8e9b0822247c08d80a903f600443638ee9044202ba021c0a507b500f60118efd064e4434346944f0816023477f8da726f201dc6ff402f805e00f46d3402f805e3bec1a480f2805f00bc6ff800780463bf41a093790d261cdc34786cd0d161a5c04c8003099a0f6c1db83b31dfe3c0c77c8cf700be217473a8eed0306001c74d402f80463bf41cd8efb007a369c0528341005e1ccc346948700923b44036882b11e203c201ec00111ed00be1cd8efb00463bf400184cd014a0d0401e40238086011c01180f31de9008e000800301c6369c0328dff00460264028802f0086343c0358efb09ee13941e08e9b1dfe04740338ef907760b3403a8e7500b6027439586af0d1a1a7404886a8813b3be41bd846d018102460c28d19277e07ec10d8f01012a0244776407581fe297a033c0030086011c033406b808e010c0718da7008a0edc1d98eff29623be2033c45b1989019600080031a1e43b42dc8065073e3bea032c0030002127487680e31b4e343c0328ef5008a0edc77f84e720890196021834b01e5010e00180e31b4e13346878ef7008e010c77d84a1076a02940228ef506720f6c29c87330d1a01ac9bc94871bfe3b441d1849d0a5a45942c94043808e3bdc00180e309ee139474d8eff00863bd406c84671c72105405d4043800613dc74d84e51dfe038c6d380a11dee0c9401380430dd21a22023c4650005011600184cd018900fe8158da6807b0e54058401982364a2c20880110d8d004e73a8003099a0cec9bc868f0d9a060c04e40038032000c1c780030032004c77a803d063a37fc01f8da701c60da41aa80d71dfa3c0477b8e390822037c74d809b008a3b4428e82cb1bfe00ac17587130e2e437c34c830100ce3c0c29c91ab02a5011601f8da701be3a6c01e800306aa3bdc0718efd01ae38e420883691e02006402f80131a1e011402389ab00ca15ec2b98c7f12021402032cae1209e19042f794e300ca15cc63a813b13e101965f2856d17c5011e4b886111502413c09d8a54808b076492194e311da522c41b86f1105d0106363821d028100fe6ff800300263bd401e831d007e159c1a98ef705960104022816b007a0c749bc868b0d2e02640098ef5005605d468681b300ca42540e582930a3616cc84e8eeb03a206ac36f87a2808b026476881b302da4252020c03d000600fc18e8dff26f21a2c34b8019077e000402080131dea00f400183531dee0b2c18e93790d12437c1b38efd267e3bfc01e831d26f21a2c34b8689013200bc0098ef50056014400c800307aa05d468681b300ca42540e582930a3616cc0bd8cf7029e41fc73a867101fe03ac26d8a46807f3c0401e831d1bfe026401f800300320efc02f80131dea0004022882b033a011c101880d1dd606cc84a81cb059208d442387df07c20ec2023c57b1e0101166ff800300320efc009803d063a0114023851b0366072c84e8eeb03a23bb402f874f0d423c0a023c31d26f21a2c38a80991dea00ac02f831d212a0bb416482cb0d863bdc54a83511dfa10fc2268a8303b22a82022c31d1bfe4de434586970002010676881b31242072c0a98eed0e9e1e6a00cc0190082036477e404180263bd400c80d71b4e009c01e831d0082011400c80131dea3be416686890e22011c09a812d1dfe458c73a40478d161c540238dff00823c0400a80010032035c009843d007a0dcc77a8da7004e3be4166831d1a1e01d47848ed080eb035c876806d0de6093c41583071ad6184431180d2808f010478080150032035c009843d007a0dcc6d38ef51df20b34001831d16e602640d990950396146c28e8ed101aa427474d8eeb01fe074473a8eed1e0604b4104867680833be401e800306a63bdc1dc80131dea006406b8da7004e0b3418e80d51d36365c34490df0e224cfc901837b14963bfa00ccef900263bd4001803d063a38e400c836706a60da477e8ef71b4e1044013944f0e3e1c8c832869302fe365c67f8e75020e3a6a00cce391df200640238efc8033004c77a8003007a0c7407183511b4e3bdc1dc80750032010469b4075800600f41a88ef70772038c6d38f0100263bd420384151dfe0f0c03a93cd1d3501d677b80a120fa1de426540479c72000c01e843d008e101c20684111dfe3bdc1e18355279a0392023ce391df2011c01e831d00060d5477b944f0e3e41940bf8e7501be3a6c08d80c7000a00f418e944f0e3e1d3438d871500263bd41668cff05d611b41ee80f908aa04c43d34047887a3c0400a8e3900263bd4001803d063a00046d38373004e0f04022868921d605fc73a80e5024a46bc8239115100a1fac2de8df2808b369c02393790081004e001803d06b60d7c1a480131b4e3bdc77e8e39082204fa009c003071200f400183491dee) (ReplayFast.packedGroup 6 0x88c157890302ea02ea01ac0350a4205e45dd858d215502ee5568022804b0abc05d8bbb083603145da85211586240c2d88024818b02ec5dd841b224e1eac3b88d6102d648e45dc40bb806a02ec6b0816b15c22ed4a2a8bb68177291c01a822b055e225c17894cb0b1a14bc11a8bb70ae63cf201ac0bb018a005c5c189030069031e2c394a681770fc405d40c5971e161452340359772008c3038175148e08ac01a40bb976a02ec5dd89b5002e2e0c1488b8f004605d45cd851e8177291c00b8bb5018a02c605880ba818b2e3c5da802302ea005c5c18897136a0a440618ba50882147a061c8d5018316444f240b181862ed45c180b10181030e2c394a71586240c11a85b11706088c1528d2f004d03065c1822b0b5e181401340bb8af62c945db81810a120ada058c291136902be2858522815b08aca5c40a99d0628ec75b40a78a2614d2052cd931b81028e2658f9c81430af4535409f8fd609fa04ed469037e008204dc3d90af22a6204cc6050f8223043a0881a812306f414b8282811b0604000407793ea0bec4ee4029805226e404685af0b52192c20d8076811b16a42d78c5e80ef074c63e40298052094c03d4029962e16a42d7864b002e0f9c26b858300ee00a453c8c7c8053005c1f3862b0052074c63940778b5e27bc7258a0080eb35ac218406b892e043a033cdb51359019676c889a80971924319402f9ac205cc1218623009600bc18e846915c218fca06888f0742196406b80cd1c7e237c40f82c906de501c03291b903ca0004133820d078a00da032c0d500ca019c10a83c480cf3e0c7cd8eb908a63e5a032cd6101aa05cc12190dd04ce41c48d693db03f637447bb8f831f363a1475c8f97014219ea017c04b0c4625fc032863f0c8219642c88e3f11aa00ba032c2430c4603641348d61111e118402581b5005d012e32986a701c642a2017cd6102e6226c26088330486188c4bf8d31119a2094427802f009605ac03281a3009a00343704065981e2f0c9c88c128097090c311897f1a6205d407180d925b615244498c0f0e8616bc5e18aff139d00be31180230c82156c07080e301b200bc134403d83d241b2017d151127a26543f7825b035230fa011c029005e23745eb802315e200bc4bf8c55007a29d2024c5af008f50b4022c707224500be5aa802f27fe010e2ea8000807f28441a3402f805207e45aa802900462bc401f8c550b6e05e4105802e807f29d45eb803d8b5e18140ba8aff13c500d62d48794805f29d462b857327fe1bd2014c02918aa0f7462d402998b6008c2908af08047008c62d81750052391a011c02317ae00a40178df10ace31640ba81cf18aa2b7453a85bb1aaa24aa017cb5500462f5c0ba81f914ea315c2dd93ff0baa15cc68e892a80530a4c4f1402782ea408a011c175004500960ba8dba8047089c15781cb046a0066695806080271854910400b91ea1302003c46d070d000e16c83c7198a41ac67b8f2d01f10006000802300323bd40098ef7001638e40018efb01ae369c00380451bfe0edc1d9805921da3bfc77c80d5085a0b6446f842a8007000c0058e3900323bd40118efd01ae369c19d8029007a3a6a001c0131dee0f040058e3900323bd40118efd00061334347874d004a009c189840701ae369c19d8455005e0f84780402f801638e400180131dee0c4c21488631a1e204c127877f014d009e012868b0e2a004c77b82c905ba0b6c0178f0100323bd40058e390006008c06b8da7004e3bf419d82eb0a3640fc05385f3200d00be0018023003200742b39077101a029a012c3e30005002e00c8ef500463bf4000800b063a0cec01a400b8186002c73a811f005e00946d38e9b00263bdc00c8ef50046000c2668001009a0d541ac8efb1e0202a401f8dff005603fc69a403f802a01341ac907706aa43b4908849d00e6522c16c885311b500960118024805f000c0008d0f007e3bfc27784ed1df6037c6d38007005e37fa01fc00b1cea008c77e94af20ca1a3c051803d80323bd400180011a1e50c49bc8efb1bfe13e4017d01721d9002e01880191dea00bc77f8123007a037c6d3800b1df60edc022400b81be369c001814b024a004c77b80011a1e0f0427c800b03f61c646ff937901321a248d4838b1df100f601780230186004c77b8003000213f4a3580e4805f016c061803100263bdc00c8ef5004600041e6813119ee03e404a8ef908da07ec02b802f1d36039408d804d06aa3bec1d980a9270500be00c8ef50006133427680df1df627546d34029804e365a009c2f90032008c00180011a1e004c6ff90ed005238e406b921113624ec405340298002004c6ff90ed0b72000c24e80231dfa006477a832105f21044014823907c63bec1d2836f009639d406f8cf70a0500a60118efd0822030c00080131bfe43b42dc82f900323bd40018d0f087212d425e80f9205e39d40258efa8027008c77e80191dea0c8417c8003099a00a477d83e3002638e42088239087212d425e84ed01f23a6c0178e748027006477a80d70026369c77c8099077241f429c8118805f4f540c1401380463bf400c8ef50642035c6d393790d12437c99f8eff19ee004a014c0231dfa006477a8321000613341da809f008a0f6c6d3873301ae4434a288e388033000c24e80231dfa000c2668001005e3bdc01e8efb073637fc0218ef9007e))))) (q (q (q (ReplayFast.packedGroup 6 0x16a44b0417f81b2223a01ec17f005a073c10881e70cb619643118647048635840b98d3d00420b8440f803d1ac205cc69e92c92496090c323862312b609ac010881f04ce04cca06890a8423073c0bf802d1ac205ac311821112aa090c11a869f04d62c5c4c7924b02ea03643208567037e18349b98b1a839f05fc0168d610c46255469e8647048625fc0bb87f3046a256c13582670266035c06c8775103e0e8484289330346130450c81a91e7505fe087817f0422073c1139348839f1ed4387895502fe263c158821082ff148408787b10d0208440bf81cf0cf22a8a0bfca9d02fe329a108c21112aa19845f28647043600b44d8821d17ed086e4aa82111ac205e45fe816b0836043c3d587712472300a108c95504222fdc10d924b0059086e56b943714b908461218211005a0f745fe877f02ee256c9578fa917c9084669e86471ac208443f9821a843b23f45ed42119ac2188c3238d0704220fd410dc8bf17b508466b0909d0e39083e122811481df1a9c077804c841320ac2eb8034840f00547b441f38a1215b4339415f82be48740f94203998a34541d341fb87ea03e20c9c52d1a6104de09b8193261605ac0fd866b28aa190c00b858d1a16429c2ea91c104060234541420383264c2c0b581fb0cd6515432180170b1a342c85385d5040623f40468a768407023454a4193a61605ac0fd866b28aa190c00b858d2382429c5b0813716d623f45ab41378cd618fc2f9930b2382429c0c9814b00720734091813712d211e47cf41fd88821f920fdc66b0c86159c68581fd002e4c2c2c6816b18ba07ec91c8c6283f719ac0fd863e83fb19ac32185670c7e182468591c103fa005c985858d02d631ec8818c8083fb19ac6858643002e163447e81fd10d6326a0fec66b1a16190c2b3930b02d618fc47e886b03f648e465041fb8c1226da0c9c14b0cd6190c8e090a709fa330c0c941d3820616bc4de8b7b07e62f1a0e8c66d0296073401c8207046d073e08787ab0ee20f8451241c3930a30a20e0c577005906fe695902282cf059c51a41a9806a08949b041a783f2161ca5441a1a682288a0c3c28d092a129430a81a70342061c14685c7092a129430a81a9037e317c84681f917fd06fe24a84a50c2a16a4890901d0faa181c38781f914ee17a45ec41a98b36356c80e41a18342061c1468495094a18540d48c5d037e329a0d4c28d092a129430a81a78c0a16bc80e41a1a69a1f3424a828d110223f486481870a7209bc2528407099a16ec62f85a923ae18646c184c1093635b476c8af311be15346b34187851a125413784a50c2a16d40d082f51202069c2c685bb06d617ec0d481c111fa070c499884716b62f749e481868387126c2528407099a16a43fb81c30c31070624d858d06d6141c2fd89010b760bd42da828d092a129430a8407099a44843e681c10b521e0c3b581c386ee360c74c800a8383318c8468847180506a60d08901051a12542528615035224c464a8c4f037f16a42e241a9880e133426081a1120216ec1468495094a4d346c187cd20121eec3a985a9288623f462841a78342240447e85bb051a171c24a8901005a319c2d48d550c3106861468495094a44843e687d30ed20684a1287f107b2005c1f88bc3159616c4a4741a1a2421f54387843f088a4ea400b8bc2833b162c88e419b8f3a1e3c80341998c0a338a0c2c885130d060e1f082a682ff08ac2be4167945a04ec4b341658b6a389204fced5013d058e288816282630a3c098415b891e358a0a9c2d9078e461c3e5414d8bfe1e4a0a0d4210ef504fe1fb8210826b17dc4bc41318b6243d2096c5a90a7d049e334886302450496231801682471e74233924b1d7a13fc661842a823b191ca0a80210ab2092429d40eb88c23d9201ac035145e03ac6b0403594c6005c528896d0246299c09d84950c0e336c00b8a5104a625b40918a6702760a4401a89c90b5e04740814123806a119c33483fd01d703ac45881790b62286a075c96d01d6159c092812314c5049600b8a51006a04ec3ce8a668247005c528896d092e181c66d40eb802e29444b68035024604ec533924b08ce28bc3ce90070be217cc2f7861f207e29ac0bc80eb1435048e00b8a5112da0a440b5819b02f2040c5369373092e298a01ac01714de048c0928a1b006a50d2092c3e114dd048e528896d052229bc290810314de146c06485af1b76298c24b896c823b161c30f811d0416047e32c863c823b28bc30b801702f2294401a90c5143504666188b9713ba2f4409d85e0821f106c8934103821e040c5a48a690456275c083c29125bd040e08e924b020609246158175023229a482f822b13ae0a4491d87070d7e496c0738f9f186a34aca2b41038206041c08ec98d186d041e081811d02062e444708c2b02321784061823882072e4408188a713ae047c619861f024630ac0838d9482471d0c3b140138456004a08ec98d0239047e0b88a68823b492c61b4119985604ec4eb410f802e2f2a084c2a51e61041e1448567045a3d2a07fc0ed004903ce2ec922081d7186c43f40cd811a00b2062cdf3133902ee999828f249a1c1a01ac1a114a100960128bbb018a00945dd8035158650dc5234025804a2e0c0fc8bb7148e237459280b18baa0232012c2af004a02ec5da80cd177602c452340cd817603161ee8bb4817700d456185b1148e) (ReplayFast.packedGroup 6 0x524c0ee8d6a8407010416e82db003a007c12180ef1ad6215c22183192926020402681dd8422175a043c0170b722622020cff10486005c0438d151aca4ab43538041036a358441e84290042055c1354087810e013404081dd0625010612190fd0082099a043c5d70d4e080c2c88317062a021c10dc7f31ac1080e2eb86a71fe2090c00b85430a9e4cc496d81b508520f4c0f9808121da080a108c6230a9616520afd21b02bd083628b802082c3494c0b041d183a2005a0f9c6f31b59078e1fb8307251907861968d7483a311940e841df941a327c33a8bbc83b70a949db8066839f417c4cb90dc826318143038b56824b196c321411382ae21ba05bc79d1986119c43180df009a26fc09340a9894612a45af40978c8e091482f8ddf02b21562018c6db0cb2082a015cc8f215e321a008d35d26962b42004c469026d00160fc804280074764709804d00fe01f40408097017202dc05a8f8f1e7a004407180d70006072c0ed885b21a23b9a001c04f1d6e393408d80311f2a13547098005015203e4001846d1f0e0ecc00486c9229e088477440098e521a5c1bd8009277d001608d8e072516001401586cb1eea43dc4798956808310a46d440119f02013405c8f8f076a02d475b80b71e7a025c0718f9509aa0c9c01a80d71c9a104448f811b0022010202ec20d00ba1e84475410d83d64272085c6050b5e02b205dc3c100d2098a046c61721dd015e7d586fc80ab0a4c0f940538ae64d6a028c5a90ed5013e027805100a618bc1f0804e80a7182c02740518f56014c02783dd129a013c290805080a7432402b80550b4101463d590c900ae01542d0804f07ba1eac375894d10c216c4027877f107605ac028805503bd013e085808d021a21b405d804f10920a4c02980551042044c36086bd0dda1be49f9888d20be05ac557411381760234027810b10920a4c02980510226125c457410d81760234027810b10920a4c0e7805300a2492c45c849502261b043c086c50176023408581cf249622e424a804f10920a4c09288c48217013c08681cf0176014c085813902762164431812710a2122c24c918d10a9042e05d829100a60144a2e87070d7e042a090c66908ce0ff2086c0bb0522014402a8227261a04c205dc08d0fda1f6c02787dd0446014402a85b10175013e086804f03c2078c01189230922023445c829100a6015c02881212181078e0e7866903c2013c029805700aa08443c587890e021d6410f81e3045a1244860822f0522086a117c08d115d08b6027808d00a6015c02a88b5124e0a4413a900f112a122c6734211809e015c02a82110b42087e0298057125e430447f421180ae015433f81e30b42013c04688c5125e2534148849106e1078e0e7866903c626720f0c05700aa07843ab87810b4220220f0c04f0ffe014c02b90c10fe90436027805300ae04343ff8d5103c21d5c3f1878112fe200c8638808821b013c046805300ae084414888b51aa21d5c3c088c5039e023402b8055218e169445e80c70219084624a804f011a014c02b8051048222d46a8812184221d6a088c60524d501d63348232809f013c02b805500ea0444404821f04590446029805700aa125409081110d821af43c086f90b4209d444f4121811a015c44688c5051a1f2203ac04f024201d2116c08d00a601543f482750fd9048609081cf03c602344d888b88243015c02a85a10f161c040e781e300a609d44d8802480eb073c0f189b1127d013e0e781e3011a015c02a849b0b72339c8b28121117223142d485a10f0a1e0486487730fa21e4489088b30c420fd41228821255622a4027845d2996522436e8075117a0f54086849f23cd013e2d481cf011a013c41092ab1152532c45e857b247217440b58219013904860e7849b03c616e48b2812107ea08bc49f8919094a1854116422f82ea015c02a85a10f021f441178291100244843fd422f80ae1f22090c1cf0936078c2dc9165045e0484116c22d101224fc08886870d79048624d81e3039e16e48b280550bb2177c3098617021a08dc0ba8121039e013c404893f1106044417f86c524d62532117c49b03c6073c2dc916500ae08bc3098617021a08dc0ba87c9101224fc120c13b214a044211bc1e3009e0a4441287e2845f126c0e781e30b7245941168809127e0a4409d84950222129436289190eda08bc47383d909ba112c47f422f91fe181c32885af29962532116c05700aa49d20e7c80f039e125c48241cf845e073c116422f8c0e2412116c08d1192203c148942b1081086e2d4847683c3014c02b8d51224a4c0a092c05700aa16b42d185db0ca1023604681e1024a04da0f1ccdd18dd078602b805512c20784482821b0f1216820f0c65d0caa169c4b0880f011a015c02880551082078c4a88a7110ce0a4c2d0822503c1078e42085a712c2203c863878b0dde078c2dc886683c7014402a829303c5086e046866d00a6015c3ac90c1050e24d2046c22d00ae014c10d808d043a24d448290c10eb21f4c3aa873d009e426c44488a514562472116c21b011a08742518934811b25140fc88dd0baa20c4086808d10f9086e10e821a843f1bfc2d0421d91ae04da10dc80f128a125410d886712c2210410e89510af6015c02a900f12ba0a341728381114508761788016843716c4149849500a6014448286070ca208463628112839f)) (q (ReplayFast.packedGroup 6 0xba041c00d009d01be041806f17b22b340368bdb009e294c11a93630af6021e006858b1e79020e566804f17be043c20d87b10d02261c529406f809e01b40208bda80db01b45ec804f12fe2b34529857326b2261a036c61323462dfc529404f809e2f6c59880b114a5013e027807b17bd013e0368bd900de008c5ee8b310c2e013c5e183d90af2142c04d858f19a6127c2528bd506ee38a45e9406f80da2f645298bdd1662185c0278bc30af212740378acd030a52ca037c5af0b72137a036c04f1786019401183d914a616145988617025a2f72032c6690db5013e032804f17bd019652980650efe50dc0bc8acc80cb2f6402783dd17bd013e234804f27262f6a027cb310f86294a019c49d006629c2020c901001900766888d46802b013c39340138512004a006c24304a200540328595008200542b3806d02ae007412186270a8a21bc0b5800d00ca01bc041810302f212ba041c2390306070c61e86150aa501be00b806f00da0634a0b86270486010400a85670426055c00e854510de0034032818303863e6a037c01500da084c7b5401d802e00740da8815010d00360368065002a090c00b806f12fe35842c98173001a15143538857036a4142037c06d0082090c03790511ac2055c85c80ef0ab101be01a8017036a22ac426940304463cc2036cfa9002a0194037859500da020c323905f03aa02fc0bb884b018902fe2cb80148107090c00a80650b2a4b6c31382670266005c37b8d110552013410a86a7026a2ae42cb406f8082005c11c806500de417c08c877f07ba040a037c041002e019400a824308d61e1c6a7843b0b2e05dc29b8ab90b2901b6032801512fe165a032c243002e188c032897f00da099c0da80c30486188c0328d6100da099c00b81b502e609ac099800112fe0054020803501ae42142c8889b09820aec07c8dcd132a48b2036d24b0c4601940368d031ac205cc121800d0d4e00544ad8545008221bc42b81cb09820aec6e681b31bbe07a4708406d80ca358400686a7002a084c0b9824312fe188c020801700da19648398e3f0b22151442b886f09820aec7cd406d80ca16e402080651ac20034353806d0106090c0b98015011e46b42a288570472188c437801712fe040c30280350cbe122c2b1816280db188c121801700da44f4134406d8c46036431f4065802e08d40208065020600542b38035002e094c036826f20be05ac84e817b0d3e053c0008591035214e478b818904021b5487981b70376061491c406d8082005c0d4804100ca040c01a80bf02da188c00a82431dae01b413582131e7d01b60328041002e01bc68886f700da044a05fc01700de344437b804100ca01b431180150ace00d41218acb157603240b580bf22821c2436f81ab02fa09ac089cd59042a3cfa064c041020102fe0208017035101be0328623123501b600b801b00b206d4426940302f65002032c041002e08d40d48065036a3cc2032c041002e06a411a8d2d0436005c11a80410352090c12880150c46010412181770a4e21bc92584c105763cea00ac24304a2019486d806d002a1efc064406d848602fc020806521b600d400b8d5300063e546e7806f039605cc0368f3d045622ac5e8883310ae4f02036c06d0366384a05fc06521b6010400b87bd017e01be11a81a91e790196020803500de045c0ab814d0226119c032880b002a15ec32c810300420bcc1c841178486241a089c00d0d4e05340c6815700de090c00b884b01b2038413481b5041a008408988251ba6215c16d830d02fe43346a0836321a2045c0bc80c904b505fe00b86f722e5058e02481d2829b05fc037c06f0c4e188c0208035002e038c4158235017f05e40f8406f8082189c31182610f7a3da2032c0410486188c320863d0cb6279406c888f04d6062c03287211429010605f806f0082058c18f814d063e045c449414d80fe024c1f540bfa4963584037804102c6068c06c86a7063e0e7c00b814d113206d405f852b0f7d02fe2cb80c9017d05360b1806f008205342ca80be82c73584037804104864ab4006816301ae038c96d859500e1058e12186230d6102fe7ba8d7d1f0101be05f806f0082090c06b86a701b234c431186270b26379c0c840bf80de035c03780410486005c3538163017e0b5c3118d6101b217740a681919f02373c1978f94817f005c05f41638486189c16b80bf9ac21b0c29681b5040d021e93d819080df0104121801700de17b43118627017e058c0da82611a221bdc02682510bba12fc1cd87bf10e60e640438e0b011e0a820b1c06f0c4e188c12182510bba3da40a6c41b04ad02fe0378627048602fc0a6895b04c9053603786230c4e417c2ee803d00820984051814d11f201320a6c29f00820f1425f40bf803e02fa037c243002e207413581b500de191c6e9905e80df2074121826b002e06d40208d110dee01343538d3105ae058c36180210f7e18040a68595200e16ec1f58a4c8083005c02082d11fe20774037881d036a0082037c1dd008201bc1688ff10486034435388cc83bb01040ee820305a23fc4121801701a2255c9da86f7162901be10182d11fe2090c00b804d00de344413341dd85a2077410182d11fe2005c37b881c84070b4405fcd03017e0bda0eec3150626062c7d4404180820b74121801d003e080c6a3885705b6110c18c8081009a) (q (ReplayFast.packedGroup 6 0x5c5f9809993fe314c5498605092e512a032c027005e001403280b70882112c081809918d6218c643410394fe218c5454099804e15fc01382e7033605d42d78098816f005c0068027005e00145398c4d009e15fc30280b70c3e401c0ba80230b5e0f649314065802e0034013802f00ca313402789e1016e181430f90071086008a05bca7316a602c46274065804e001403280b70c52147a05bc065002e009c00280b71386448c2bf87070ee23bc44fe40b7892e009c03280050a3d019600b800d005e00144fc8bed0ade019409c813b190e119c05b88631a763d92032c01717da00345b2802725e2517424f87070e7607f41ff8c6b07da1884230843501aa3aca017c3f1007e00140178065161e2a4c11e8c530c0e2494480802c80cb00bc002858d2996240449d8b0d02ea1304032860714e6313c60485731b010196032806d14fe249457d40658ed61f3403291211911019630c8a8b124a2c1a017c017000a019401782bf000a0194017800d10be285c23f4065802e00345198a5700224b7a017c017004e00fc002810315a22fcc2c280110b6200bc303892522da2fbc1ec806517d5040e01f810318a6005c11a802715de088c2c2806102e234fc2c38c4e8207181c081898b161a2bfa081c60700c100fe0818005007e2c3471d403f8c52040c1ee856f00f6240401f41038a420f74a198a8c807f50dc0814005807e00140848183192500160878291052604240028d03048a191c1ee8b0f15262fcc1f48b690c2e417c6ef8de502d6368464c81e5000200840e68a0b273a3104980410f821200fc08789f8821300fc08889f9043a270c084800520be05ac9c889fc8223044408a811795c2003208ac21d007e0a445f68109000a2cd45f886170af60314089c7731c550446088821d13f60a445f74111843a042408881711385044610e8109007e0a445f681111ac205aca2a41118f862cd2084ca57052225ca002cf3702120a345228b8102222ecc46e800503f21adc591411182120a3401f83dd1759042679b803f138627e4084810f87ba27fa084c97311ba00140fc899f030227ea01fc1091e6e043c290817902220a344e1803f13fd04465c0803f1765043e087898b051a2b02087c28b052626ca084c109048a0e32084c10f0c9a04440848113131625cc029c22500a5044e1498291161e288456888dd000a0604558411182220a4c1488b0f03f22b42088c98b13fe0a3c0fc89c2821f09143bf852102ee12ba084cb0b052627ea081cb0b0aea2882014cd6102f2253c6b0817911ba166c45280288203181c53e40efa7260032064c5710b0200b203ac569038101a6122828501ce4e52013c0c900d203bc013866908ce18fc2f6861f020201d4613410181de0324013866908ce18fc30f8017179a00345a58c1113b2125c14892cf047202dc2548931231a4bc45c980e7027200d669d91fe804f003400b8027019204045e488ab0212040c0878035012f091423091c10cb6231c04b4035965e185c11c84a5006a417c5e7816b2601043e0878111004e158c08481030c0a2f244de849500d200d40b68acb0b5e15ec3d28255179d04461528ede821f009c4de8bc90ac60424081849502d600d42bd9373179d04260138bc9137a2cbc45581010192161c0848b7b030e19d411c8bc70c8a0fd45ce84d8821301a406481010416009c45581090c8e05dc12285588213032408080690722082c2c3861f1b422bf2063d23b0e1e0442013c03502120abc08080c9004e031c2b540278456042414880270c2e0abc081857b021e3cc4152905f02d6440c4ed410f855e438479281cf102d04260848101019200d40ba822b037e408c0d38742804f0424080810f022600d411580c9018e04c4013411385222662087caab044e0a3c08482af046a05d40df4109984a040445880c7019104060778017179a04040818605185a16bc3b189d8820f18142d992ee8203005c0778c2d020208e42528b4b179a2bd44ec4101820203bc064866b179a23940ba8c110c0e01841598ae682034b3c06440ef81de00d400b800d02e22cba077c7c3006901a60778017001a091408a8035020e040c2bd80690b22417c00181ef105501a607780690a32340c10640698212032430f810101de005c0068245022a00d432a8601179e08ac087905f03de3cc41969173026a01a495e410f8192187c32c863e8213032430f811e820f040400b800d006a197432c865524662f3c5a68a1715d1040600b800d006a197432c86550b4e03240808103246606a40298107179a2d2c50b8ae6820f196436d4101806a03bc0068017019215ec08387910ee24324a59923925d605ac0d789ad0dca0402083c035002e169c9c287510b722b2a077c5b9002e08d40d4800d002e042203dc017001a01ea064c00d146e005c5e8800d006a2d3c115810713b903163e7866281870b9c22585e4817f127443b83e31a91020e25884f500d901be28a91df004101b60368c7b00de245c159406d950a01b45f280bf0106448a04dc09b0fa102fe542806d17ca16bc385809b8d024e12041c29113e101be0368be516020a3c11385b1046a01b45f28d2b188a27c424b902280db08740168a8500da31ec2909437160101b61ee802c809f013c0178bdf021e1ec420d806f0b7214845ec825517b900be037806d17b6013c5298083215e) (ReplayFast.packedGroup 6 0x18e0c18a3c80af060c4d44055830629f2019c18313d500a60c1805500c6001402b8bc1142600a4652803318ce181c034827116f101a60c180550052329401980571782018c0028a1301da0a3400b89630c0e1aec1f9849f190a115c6b08173106a20a2014c18300c60014509849100ae2f042668c670c0e00a2019c1830066166a02bc18300c6015c1f48b7880af060c633818320be031c652805500c600144b18069132e0a6402b40c78ffa0152031c1830c8a01544b186d900c500a60638183154e005c02a859b00521a0c0588b78818f060c00b8a1300aa0334a5d81791ac22de202ac183002e03445e0810300aa031c06640558306015408187250b32319c00b8b1f01a22f0414589631ac2019431388a502f6036406a80d712363214353829b10f2272c652866d097101560c18103007216645098aa7163e015401641038306319c3038599154e2c7c0688bc1051607fc492802c81a3060c068886b194903e60c18aa681a3034414a92510c4e2552068c18312c62de406880f9154d03ee0c08d1c81f3060c122864704a202c460587b903f620ba068c18318ce060c64283ef087e060c26681970b824c1c85a40cd8306319c0c185c114260a3401c83710cfe06643e68ca5030e32141f2800507ea034422f80cc81a3060c2e08a13051a00e40cc87cd234616aa066c18306164b64850849f21362de2053c5b505e6029a063c66d17510076323801c80c707cc00f8062818716e417b83a4816f290c068883e80c74dfc031866e812312040024045829600348288661036a221a01cc091008a30044a98017154202dc00280c3114a2dd4058830b03be005c22f866d029600e466882c28187011460080b70b9e001400b8091177a283407d80ed1d020f9c26040b7816e31fc0488bbd141a030c0228c01002e254c336849908ca2602061c187193d02de0228c0112a602dc4528b74816f2a840588091177a08fc0228c01002e0fd422f92d904b21a42058c253016102464a98647016e02441fa80c316ea091455082511b4220bc06640c3816e01144328c00816302c40164091816e0114600864712a621945ba8245154209446ef8da102b200040108181012102de05b80c30e4902de0618d5b163228341498c7f0c2a031c00280b7193e157c96e40c7941a124463f84a901862c6414988ac8187030c64f8c7f22421f3439d8504818701143fe8c00816f254c0228c010cda052c05b8b19002e119425c829704620b1205bc04518021ecc0e581d0808b166c50682911542318440380448137522c429882e81234e74016408981ce4e1a02bc01703e60bbc07c85b9048a417c14280911f3e07a43ec8141074e02241bf805680c7005c010806305de0e0204cc17304a101ee467836f004d004603d801117c501ee52a80991222026451c80990af6191c03d89b117c2013c82f937d02d6009c4348ae100d902660088be300f6295404c809b24f242bc24f8b2100d9026e0088be314aa15ec2d7860502ea1e8c3d2877301362b3ca598be6813729542bd85b904aa2f9a04cc01117c629542bd85af004e02645f0804f02ea030a04cc19b00f500461f8801080f72fa403d8a5501362b3c04c8be312024ce403640998aee0264936409b8a420f745f1409982da15ec3b8923917cd004652a804f0c0e183c4e08acf147224944f9806d0b0a0042041c2a50105021e54483dd150501961218d610d3e4b6a02bc14702861fac02b404989360012023c65b0902139c005403f863e009a017c09b231100ae2c4811c80232404013400580ca00fc004802f00ca00fc0438011008e00ac30290af0092001452b8a21151616cc3b14005800a01240438011007e019402390af005e00ac0ba809915a24e6c5f8409982ea041c05b8b06805700ac5b24047802201240178005008e2a345848bed191e2d9411182c0808f021c0248099008e2fbc15f805515a1011e04c8011010e01240238ab116ce217c02a40478132021c0248047092e11fc0f68c4e808f02640248107008e2c2a04cc0050c520262023c049000a1df4568847f008d0046024803f00ca00bc11a80111a5a06743118d61281a272c0bd4087809200fc017897313f2270c4c58223018e267c11a877d0af6021c4fd40c792e601244c58223005e27e42d98605007e019400281ed204627ec8578174809300fc0328ae1007e01940048049018e2cd452b80b117dd011e2d780470131031e063803f000a0424309810302d609442fc89b102ea198c80483708213031c2d780490c0a00fc0328005151e27ec5b3822b2792408c3b1849f24f2113a081d455018d0126063803f005e001446e8d6102d6040c0f3866902ea04240249455151d0426a2a8bee820700fc5708064818f00fc032802f13f2031c46e8bed15c22a340b88c8e818f2a345b2802b0162323a015c53903f200ac5f693af1c5a1c1204cc60504962a3a01fc03f018e12340178c930c0a2a4c0028099161e16cc0b687a50dda2abc0d7871d176606c464c4099807e00bc64985af007e031c2468c8d000a314c04c887918e1026601f8937000a00bc64980c7091a18143b581f30f9a02645d98647048a4e748d1802c813300fc49b802f192627fc063848d01322fcc30288a529762da2063c03f01322fcc1f38064816f04ec0634099807e00bc04c8c9280cb00fc032802f1926)))) (q (q (ReplayFast.packedGroup 6 0x1540fc86070405027e04f820112aa081c0fc820d052602c402b420d813e080410381f912aa0832103c09f0402255410380c7041b02c40874207813e00b410089550006081c10689250302181c0a1420d8b62184c001820c840f027c10085b1005a25543098245056a000c103820d80aa082e30391dc840f24941128d09108a3472101c02d236600a2100c003013e07040d9823503fb00b40d585bb1a8646c20e2c0c700ee04b204fc647048a4e743128d03013e180428c8020813f029c04f905e81e30914078409f848a1ee404f81c5290102be0578028818b185c062409f849a41fc0ac809e83f3031c149818a825704ac08f41a383463dec0a78dc48347068c0c28dc882b7056c23a80ed006507d60128471022107c602f80f883db123c95341c9a5da00b20c8c66321964e0209fc13f048a09441c680f102d600e40d7857b0e7e00a209fc089002e000c122814100aa128c82f83f102d603c401c8029035e1cfc285911f25862b142b3948b00c6109c066408980060914323866f208a0124128838d01e205ac01c81af005202240ea911e81e320b4a408284811315ec91c873f27221dbc0d7819101120a1204fc82d2901002e0de8093048a01fc04f92f3135a1b940b9817902d616e40fa808f07aa0e3c1ce83eb19ce19bc86e9173041e26b412282851a06191ca408021017602440058ac708ba0c449ce813f0a0e279406b8567039203c40efca5d28aa296a0e4c175039203c43bb897504522a520e4c245050a039c0e48037008507263bb89a7103225ec5248976837f4e6c06641bba73601520dcd3b7065a0faa0d8c1871f1d009e194802683470c9c013418d864a009a0c3c32b004d0616197802683070cdc013417f8686009a0bec331004d05de19d802682db0cfc0134163866a009a0aac33d004d053e1a08026829b1614013414b88da0fea08fc46d098d03f623680fc800b120c002411d890a001207cc487000903d62448004819703d400240c9870a0012061c383000902fe25b800481770fe400240b789320012053c3f5000902763228004813302dc00640979a06025a046c2470131022e1a880ba80ef16bc9c240718992471c263406f8c0a155a023c4730009004e502802c801f281401c400380de05d4007803900062404013858503761914325864f00261b640388497008e0422038c64b0c9e0634023c22b1e95004e0ba800f0072000c48081bb0c8a004c24b8135011600340c68a170285004e0ba800f0072000c48081bb0c8a061c045800d0212285c02b400f805201c40b6800f030e125c09a400f82ea06ec32286d9002616e4014848b0c9615ec007938507c6180c3c840138212125c027400f805215ec0ba81bb0c8a1b64285851b0c96009c2cb800f06ee16744ae90c905ce1e449c2818c801f009c0ba81bb0c8a1b642dc802900e205ac28d848b20a6004c82a807707f24dec240804709d6032c007407798da16e482a851b017e191436c80c307be06f404e92f31359004e013857b0a3635b406183d50b960b9c08881a300260632038c1bb0c8a05d42bd923927221dc43c8898700e2125c08486d9030d01c609a86d9009d01be0c5849700a9000e03785b50b2a009c064802d02ea06ec24580290b76000c82989e91fce077c24b8076800700b42868595004e03241bb89af19a60f5400181c880df00b40ba864b26320ddc9768028809715e401340458b5200a201dc9a312ee0604504402b86da01c40134029808a06ac02281a7005600a40bf800d01f205c4341802c805700ec01580050052363a01dc0f902ee0114325864d005600140be814f0932029c0d38d6d0f86023403787e7005a1cf417282f5118e00ec202404581f200a40bf817d030a201c38381bf224500ae0be80450056058c303802902fe1d8c0c2402b834e193423680450362058c0be802902fe053c0d5818501f204ec278923b023a1c1438690090ed24a44a12802d24ca00ac0254045808a06ac014817f008a047c147817d091e181c3b58707266603e2022c17d008a0474053848f0c0e03e4014817f15fe0612053c02902d2069a046c02902fe1c2489180f8808b0614014817f051203b4022808d02ed01160be81cb029a123c498814b08da003422b83e3008a13f40d384bb02f2029c1c39318808b05f42478931008a052a0a6c0ed005205fc144848f0c0e053441388070f7612b425587070df209d41398155204606e49fb40b1830602c201cc183007104060c1810083d3060c9f44077830601da016c183005907960c18a6483bf060c29941dd830623ba0ebc18311d107560c188fa83a7060c37d41cd83061a6a0e1c18309d107060c1829c837f060c21741bb830608f20dbc18303ad06ce0c1859e8363060c94341ab83064c1a0d4c18325f9069e0c1859a8347060c624419d83062eaa0cbc183171106460c18bfa831b060c5ef418b830625f20c4c183140d061e0c18992830b060c509417f8306301a0bec18318cd05de0c18b7882c7060c652414f8306258a0a6c18312bd052e0c18c84828f060c59f414383062d720a0c183153504d60c18af88263060c589412d83062b6a08fc183163d04760c18bc08233060c564411583062cb2088c1831741043e0c18ab68213060c4e64107830626ea081c183149d03460c18b04819b060c54440c7830628a2034c18314c1) (ReplayFast.packedGroup 6 0x19a4a5081b901a6437449481590c6a207a014c015005100b61cc839720a900a64f28002804f006c00a8029004e3e02014c0150052009c00d8dc48053006c0be817f1ef5006e001801513ca000c1228251002a005c006820f1a06006c30f8319276a524c040804d00ce082200dc6471ad6464c989855c802b000c1228647002e003400d863704a2118400a91eb119a024c0ac8cf4802b000c016801b01c2038c0068017048a036432382510c6e064c10780010c72340c01f8029230641fc1408021002a0e2c05d8a0f031a0222014c0030036191c12282510c6e064c071803f005a0384006801701b2083c000847b002a00bc0148dc0805f000c00d8467002e00340dc4015802e00347218dc31d5a3dcc7b6811b082a0ef400a8f3303b63d72016c0030036091432382510c6e340c30088330a4e1642014c18d1ebd006e00182450c8e005c006801b0052094200dc245002e0034128802d02f214ac017801b086500be00182450c8e005c006803322c900b6017802c806711642798928805f066c001402d800609141288017001a340c323801b19ea056484e90e3004200b431f819305c2196c836402d848a17c42f7903e805300943108097019e16448c181fb1a3d009606b80d5147e00d200dc07f11420134072401381fe51ca007c05b03e1000e0178017001e006c48080030c0e04046aa813511f235341128d2a800700bc00b801b120200b4309801304de003c0db8003008a477200dc02f004a35840b58243002609bc00781b70006011401c869f02f601bc00d815d114a00b40e880650c4e035c13386a71a4e0fb401481d30e8e42d2014c00f004a3584001816b002609bc0db8039008a356c3d18773247200a2012c013001e009401c8033021e018c06e80288067004c137800f036e000c0128d5b008a260a012c025005a07fc01740258026000c0078613004a15cc3e1810f02860a2c303892a804b004c001800f008a031c02a828b0415008e04790988027008c00986070006003c02280250f2206dc3b54025801e04640818225005e005c02280c50ba1008e00986070006003c022809f0046009492280d0804b00bc00b800f00a60334011800f013e00a40098607000601149cd81bf03f2185496e40238052000c01280330282008c9cd8038806700bc007809f03a10096007809f005e07440984023805e005c007886b1202014c0984013805200bc00b800f026a000c0dd80cd00a5003e01785b9001e181c6ad805502f228146b0802d02be16ec07d8142801f004c0078377011a0094024802300b2008405d80b08047009402480290026003c1bb802f011a000c2dc8045284601d4836816b02f20f5417280391492008c0574025805e005c1f3802900260114019816b02f200e401281cd03ae15ec0e980ed051a050425186ba804b004c00185b904aa4dcc3e880250946199a012c025051a0622019c00f06ee00bc2dc801703ee09442fe81650fce00e417782c726be0be418481a90a7a00b2011c57b03b9004e0078377005e02342dc8017129204fc01482450092417c0bc803900160a1408e81af09c1002e0248d030196008417786d700161f62007c023001e340c82f8179007205ac01785b9008e027400b802905be4e042bd878102821f448908087014e026a007c003005e0114007802900660a343d281050f0200e46778012806700a401785b90046011c0248003002e01140628033014e010424f800520e2234c0e44041805e01143fb802d140a00e428582df0f0605ac30b8d61022900ce022819d03d222b40128111158a0672007c18b0052003c02b8d6102d605e401c81d705bd003e01787c30c2e00b40c8800e804700bc00b803300460f9c0208188806716e40178949027d008e017886b0006011401980230222128c146901f02b500ce019828d004a010611d8028806701143dd81ed0cfe03b40fa402f8052010408480330c0e000c022806900a200bc096805313e64e6c066814c80a301a408480030386065c02887a529761e440a3800d015a17442b9857b005a03364808038815b1e0410c81b30b7202b401c868302f200b44a186e4815b15ec19140418066181c00180450082033408380ad0315033601980410052181c00181c300a21f343c880452312033408a800d018a4d1c08140cd80060114328870100a21f343e491dd0cce0ddc2f1849f2396039c07680490239010600180330c0e00a401781c100a21e443e6804501e6027c3e087410366174c2e88041019903ce017809f005200e40e29311037d03360b1814d02da21ec0664041805e08d40d981c1000624040fe40338052000c0278033005e04d402a81bb142e00e40a1804100a500ce02780330522000c022811100aa08ac07980ac818b040c0e68573120200b2058d20b01f102267bf8e7d08de3de203bc4a900d9009e03b817d004e372203bc1b11b9d012e0a6804b09ad01d62dc8049075500be0b481a7007201d403b81d501120a440178056811300e40ea857b0052044c058407780ea05a401c81a70c0a000c3dd90090006198c30b8057028e2bfc0314075811205a401c80c500ee01d42dd899a818b05a401c802900061dc40cc81d50af6289203bcd3d0f9a01dc33186151072004203bc16900721f343c88d3d0cc601dc30a8839019902c6062814680a706ac016800300a6)) (q (ReplayFast.packedGroup 6 0xaac152812f20be41fc01040258a72004e2dd8f6a8017000c29c80090016004c09b80250b860cb41e883cf14f500960018013026e001401380030a72002c009802528da04dc004802d147e3c1c73d8f611ece11bc07a811d0be20ab2016c00b002600ae7278f9b081a3e5a012c003026e00240028f6b1e0e0784019400b800614e400584690006002400281370b8600ac1e2832d07a20092005c003001611a40018005026e009e0f08f6a804b3d9c6c48f64802711a4001400b8006002429c80051f3600ac7b58469000604dc7cb84d1055604a475c400980060014042808f0126004c01394b5042a0054004846915c20a9412291831142002c0118025250200b401a80a31f2e3e6c0198cc30056134444e403580060c6c16d946d06b2049404840339f2e3e6c2068e44805b000c01380150012001415288a108d2023c0428013048a460c0059281004a008c5708215012601b4016864306b21592016c06d013a196c01685f1012251b42b2402d80da4dd42b2400b8006005400482a5048a417c04e80050c42029ca659059107a341c170800a802b005c00a82a4804f000c002802911423aac01390dd20be00540ac81bd08d22b840bd8f65299600b2013c003012601fc0028033003637040138f6508c20fac7b18183030e3d7409e8f5e8067000c014800511423aac009809d011e02142348ae11eca00b431092cf014e196c07b80f9018620f46d6402d811e00140118f6709a200ac20680d31c8100ae0368b5f0f862a02013c09300fe001400d83eb1b82053c7b1401f83063d8a009c027011e00b40198093000a047c7b3801f005200ac45080fd1d56004c73d4027803e010a009c003000a009c2308f6509a2004a019c08f290247fa00fc0030052024c03f800515c2005400d801f07d60a946e08f63030605fc0c38f5d006a3da2013c027030201da015c0030066423c0478093000a047c0158f67000611847b28d45259e194c0028175211e01fc04288a11d5613440b38b3700c208ac0b88ab31e622db40f981c7040a251c9ce4033811e024c002811f01523d9c016c02900570a941229481230500a610e8002801f23740014007800624cc0064005800621ac016886308ce401c30f8005002a006c1528032800b000c4318669000a001c05b80df0245001e001879d000a0da41b283590072163401490070bda119c33484cd1eca3d7c7ae81e51ece405c24e80730e920f240034005800600e4435802d0052401c30f921b0bda001400080a503de03a2002c49d0006401c2f68669202e000c334802910d6401c01c80470f3a16344d3800f000a01142f690f10ed61f343838863024604e430f802b2332468c52e40058006401c30f886328da17b42f88467005219a405b81230076197c84e90dd208e0014276839300f500ee00188630cd202dc0918149028a017c0168029200e187c90d85ed10d607cc32f80c90b7607bc0f58216801f000c01c886b0f3a163480386090bda17c4233802910c619a401d849d024605140a490f1008e010400780f9012213b405f939f012a43740de909c808301140204047800617b42a0896b1baa197a022c48f092225ba020c003134e19a41f1938d09f500ee001803910d600b401490070c3e486c2f6846710c619a40008f61014a43840f781cf2502197c82384e327a202da01cc00310d600b401490070c3e486c431866903b60cb468280390246037c0008037000600b4014886b200e187c90d84cd0cd2218c233879d0bda18242f9832d1a0a0a9401c865f024604e406f858d021a03c4a0780e707c613ec66b8001093e169c2b3816b007637447c489d51f2100ee4d386650f9a1dc4292803b14b601ac53b403f80024ff401f90f91b8500fe01f819f1b9a07946e2403f9e6a079479d4039800600b443582a5065a4edc80385f30f3a119c05b845901e2330c02e40358d0a3d7a019cdc11eca06140bb8f5f276a3d72017c1e51ecd00b692580028057259451389a5143900a60908002803f000c00a800d003e188423092cf0cb209442ff85fd048e00a421891cd242a008429a830f018100a6001801f08c2006c00b802b00520392015c939025500a6001801f08c2006c21680cf023e0f441e181a31f2d007e00a801b002e1a9c00682a51482007c7b380278952128c540401f80061b4c00e8ccd243a081400f861f029647e200ecdc11dbe0694798401ba55a0134001801b23b2005c03c801d004e18844318461259e196c01480d728b6287c21a8d6b0c5a0bdc0b740298006005403e80f710c61884040807900e2047c053802901ae287a014c2d90fce054a013c003016a020403e8027122a35c405b8126804f038c05a807d23b2003400b8015054a13f406b80f70052009c66280aa8053003400b8015054a3aea013c00d002e005415284b1237627b200dc00313ca1e7400a8017001a035c071804d209a020448a88f90baa0c640414015802e00346818245002a006c128802723b20134071807d01721efc01591832902179c8f8807510e5009e0018015048a005c00680270052503c05e879d222900a6013800300360054323802d005218f41c582e30f3a09141288d03002e0034010815903724372014c003005209141288015002e00346818669037243747b481590f7e012c0bd402d800600a412282511a06191c00b800d005a) (q (ReplayFast.packedGroup 5 0x8c017400b800600243118015048600040b9800703ce194c00b8659001e38fc40f83a1001a11a4008800b000a09ac133813301ae01eca038959007d000600a8009000e00440b580050016003c34f8013000100566b080088023000c00d8017000a05d40058009001a000400a806d000e42e42348f65087e0042000c0030012090c311826b00020364077400180060024121862304ce09ac09980010016003c01e8ce122860062003c0070011006e0018539001216ec00b800b001e0034121862308d242a46b086590ca6006c0b98e3f103e0e8400e826b04ce000406b807b1ba2067c4ac8f3e803b14e4738401b8006002400685390016358449985bb001e090c31182350d3e09ac000801981ae00da00bc003001200340ec858b0cc1004e0b8945517e90046007804f02e200f462e810b173d002e0018009001a2b84001800b001235840b9816b12fe269c009800f000a079c32c8e3f0132135c2d781df0ec625bc47e89708017000c004800d1266000c00a8009001e08d4009800d0486188c0028d6102f64474234940d02ae002c13580d51d663a84008822701b5005600181170011004e0018009000a004c54a800d1ac205aca2a8ae1152d004e0028009001e29644bf8235144606840ba80188023013c008843f14b1002e00588fd121e0042005c04f027625ba004c003002600540058009005211a45708f07036a0cb415582a5212e170c097905f20fe00840f1802b00d9004e009800315c200560048161003a00540058009002e00947ae800300363704353801f1e860e647af8397030a05f47b281ad1ed1009600a801b1b821a9c0bb818d030605547b28f5f1ec63da4127808a802f000400d8dc1002e00140128f5d031a060c7af8f630782357c1f580b30061009600b801f1abe0e6c018401f803637047b1817f030e3da47af825f1ed5007600180150036370401380030012007c00a80251eba00b4000861f00361a9c00b800b000a357c1cc83970736473c00e80310066161c51885111bb61582019c39b1c12006c6e0887303961e7a018ce091e62054476f402d8006494c0c780310bcd007600a801b0012029400e9253000100960018015003600cc6e0401f8006005400d8dc1004a3d7c00f802d1eba00ce0bb80ea805b000c00a801b1b8200947af801f098a009e7b1814f01d500960018009032a000400a801b1b82005c0058005030a06340c38f651ec6357c05284610141007e9da9493003e3d72005c00b002a00247b58539004a0f3c2e140258036370429c8f5f030e0f147b1400b8006002429c800b211e009484b917f1ed50096001800b211e00240f18025036a) (ReplayFast.packedGroup 1 0x3001200345708003002a004400b8009001e00341218623000a001c0f386590ca611a400081731c7e0e8440f800b217246b47b28f5f1eba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33455 : (runProg 6 (evenMask 217) (s33455,get4 s33455 0) p33455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h55 h56 h63 h64 h74 h76 h84 h90 h92 h94 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4095 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1141 7),(R Z5036 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u10 10),Z5641,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6973 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4351,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1496 u94 94),(R Z5158 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2342,(R Z5807 u117 117),Z2342,Z2342⟩,⟨Z3335,(R (R Z7359 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z655,(R (R Z4576 u106 106) u117 117),Z655,Z655⟩,⟨Z1789,Z5280,Z1789,Z1789⟩,⟨Z2504,Z6352,Z2504,Z2504⟩,⟨Z3596,(R (R Z7595 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z926,(R Z4923 u78 78),Z926,Z926⟩,⟨(R u102 Z1899 102),Z5513,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u56 Z2683 56),Z6701,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3801,(R (R Z7752 u28 28) u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4139 u84 84),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u56 Z1191 56),(R Z5065 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2222,Z5678,Z2222,Z2222⟩,⟨(R u121 Z3047 121),Z7029,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4408 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1591,(R Z5181 u84 84),Z1591,Z1591⟩,⟨Z2402,(R Z5843 u117 117),Z2402,Z2402⟩,⟨Z3384,(R (R Z7434 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),Z4622,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z5418,Z1820,Z1820⟩,⟨Z2582,(R Z6460 u31 31),Z2582,Z2582⟩,⟨Z3649,(R (R Z7650 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨Z977,(R Z4959 u78 78),Z977,Z977⟩,⟨(R u102 Z1968 102),(R Z5549 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2743 u55 55) u61 61),(R (R Z6783 u28 28) u92 92),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3839,(R Z7778 u31 31),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4183 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1250 57),(R (R Z5105 u84 84) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2244,(R Z5754 u106 106),Z2244,Z2244⟩,⟨(R (R Z3121 u92 92) u122 122),(R (R (R Z7248 u28 28) u31 31) u92 92),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4450,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1654 u92 92) u94 94),Z5227,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R Z2448 u127 127),Z6008,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3455,Z7461,Z3455,Z3455⟩⟩,⟨⟨(R Z783 u12 12),(R Z4660 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1836,(R Z5444 u106 106),Z1836,Z1836⟩,⟨Z2637,Z6528,Z2637,Z2637⟩,⟨Z3713,(R Z7702 u31 31),Z3713,Z3713⟩⟩,⟨⟨Z1060,(R Z4982 u78 78),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R Z5582 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z6839 u28 28) u31 31) u92 92),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3876,(R Z7802 u55 55),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z247,(R Z4239 u117 117),Z247,Z247⟩,⟨Z1385,(R Z5125 u84 84),Z1385,Z1385⟩,⟨(R u76 Z2278 76),(R Z5777 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z7274,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z4492,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨(R u65 Z1704 65),Z5250,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,Z6212,Z2482,Z2482⟩,⟨Z3515,(R (R Z7524 u28 28) u92 92),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z851 65),(R Z4715 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,Z5475,Z1858,Z1858⟩,⟨Z2663,(R Z6588 u31 31),Z2663,Z2663⟩,⟨Z3754,(R (R (R Z7735 u28 28) u31 31) u92 92),Z3754,Z3754⟩⟩,⟨⟨Z1100,(R (R Z5013 u78 78) u106 106),Z1100,Z1100⟩,⟨Z2061,Z5618,Z2061,Z2061⟩,⟨(R u57 Z2940 57),Z6865,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4062 u78 78),(R Z7829 u55 55),(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4107 u78 78) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),(R Z5042 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2191,(R Z5663 u106 106),Z2191,Z2191⟩,⟨Z3018,(R (R (R Z6992 u28 28) u31 31) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),Z4363,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1504 62),(R Z5163 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2347,Z5818,Z2347,Z2347⟩,⟨Z3351,(R (R Z7369 u31 31) u55 55),Z3351,Z3351⟩⟩,⟨⟨Z667,Z4590,Z667,Z667⟩,⟨Z1794,Z5286,Z1794,Z1794⟩,⟨(R u57 Z2509 57),Z6405,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7608,Z3616,Z3616⟩⟩,⟨⟨Z943,(R Z4928 u78 78),Z943,Z943⟩,⟨(R u102 Z1951 102),Z5519,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2695,Z6748,Z2695,Z2695⟩,⟨Z3808,(R (R (R Z7758 u28 28) u55 55) u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4154 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1199,(R Z5071 u84 84),Z1199,Z1199⟩,⟨Z2230,Z5685,Z2230,Z2230⟩,⟨(R u121 Z3060 121),(R Z7187 u55 55),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4423,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1603 u127 127),Z5209,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2413 63),Z5855,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3390,(R Z7443 u55 55),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),Z4628,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1824,Z5426,Z1824,Z1824⟩,⟨Z2598,Z6484,Z2598,Z2598⟩,⟨Z3663,Z7669,Z3663,Z3663⟩⟩,⟨⟨Z989,(R Z4964 u78 78),Z989,Z989⟩,⟨(R u102 Z1973 102),Z5554,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6809 u31 31),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3858,(R (R Z7786 u31 31) u55 55),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4203,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5109 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,(R Z5759 u106 106),Z2250,Z2250⟩,⟨(R u62 Z3190 62),(R (R Z7253 u28 28) u92 92),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4463,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨(R Z2452 u127 127),Z6024,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3470,Z7479,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z802 76),Z4675,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1845,Z5448,Z1845,Z1845⟩,⟨Z2646,(R (R Z6544 u28 28) u92 92),Z2646,Z2646⟩,⟨Z3722,Z7714,Z3722,Z3722⟩⟩,⟨⟨(R Z1075 u117 117),(R Z4986 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),Z5591,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2891 56),(R (R Z6843 u28 28) u92 92),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3880,(R Z7811 u55 55),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4248,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1390 u92 92),(R Z5132 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2288 76),Z5789,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3302 126),Z7288,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z602,(R Z4500 u117 117),Z602,Z602⟩,⟨(R Z1734 u38 38),(R Z5254 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2487,(R (R Z6256 u28 28) u92 92),Z2487,Z2487⟩,⟨Z3527,Z7557,Z3527,Z3527⟩⟩,⟨⟨Z859,(R (R Z4907 u78 78) u84 84),Z859,Z859⟩,⟨Z1863,Z5486,Z1863,Z1863⟩,⟨(R u56 Z2667 56),(R (R Z6600 u31 31) u55 55),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3762,(R (R (R Z7739 u28 28) u31 31) u92 92),Z3762,Z3762⟩⟩,⟨⟨Z1108,(R (R (R Z5017 u78 78) u106 106) u117 117),Z1108,Z1108⟩,⟨Z2074,Z5623,Z2074,Z2074⟩,⟨(R u57 Z2947 57),Z6871,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4067 u78 78),Z7835,(R Z4067 u78 78),(R Z4067 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4116 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),(R Z5049 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z5667 u106 106),Z2198,Z2198⟩,⟨(R u57 Z3022 57),(R (R Z6998 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4384 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),(R (R Z5168 u84 84) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2358 62),(R Z5824 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,(R Z7382 u55 55),Z3357,Z3357⟩⟩,⟨⟨Z676,Z4598,Z676,Z676⟩,⟨Z1808,(R Z5294 u117 117),Z1808,Z1808⟩,⟨(R u121 Z2535 121),(R Z6416 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7629 u55 55),Z3620,Z3620⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4933 u78 78) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1955 102),Z5526,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6756,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3827,(R (R (R Z7762 u28 28) u55 55) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1210,(R (R Z5092 u84 84) u106 106),Z1210,Z1210⟩,⟨Z2236,Z5691,Z2236,Z2236⟩,⟨(R (R Z3094 u28 28) u64 64),Z7197,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4434,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5214,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2420 63),Z5964,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3427,(R (R Z7448 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z4636 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,(R Z5433 u106 106),Z1828,Z1828⟩,⟨(R Z2608 u122 122),(R Z6500 u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3690,(R (R (R Z7688 u28 28) u31 31) u92 92),Z3690,Z3690⟩⟩,⟨⟨Z1032,(R Z4970 u78 78),Z1032,Z1032⟩,⟨Z1977,(R Z5562 u117 117),Z1977,Z1977⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6819 u28 28) u92 92),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3862,(R Z7791 u31 31),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4219,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5115 u84 84),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2259,(R (R Z5764 u106 106) u117 117),Z2259,Z2259⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7258 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4477,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1689 65),Z5239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,(R Z6068 u31 31),Z2461,Z2461⟩,⟨Z3489,(R (R Z7491 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),Z4687,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,(R Z5464 u106 106),Z1849,Z1849⟩,⟨Z2651,(R (R Z6560 u28 28) u92 92),Z2651,Z2651⟩,⟨Z3733,Z7725,Z3733,Z3733⟩⟩,⟨⟨Z1079,(R Z4993 u78 78),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5596,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R (R Z6847 u28 28) u55 55) u92 92),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,⟨Z3884,(R Z7817 u55 55),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4330 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5148 u84 84) u106 106),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2316 u61 61),Z5794,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3317,(R Z7298 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z620,(R Z4556 u106 106),Z620,Z620⟩,⟨Z1741,(R Z5270 u106 106),Z1741,Z1741⟩,⟨Z2491,Z6276,Z2491,Z2491⟩,⟨Z3545,(R Z7587 u55 55),Z3545,Z3545⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4912 u78 78) u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1867,Z5492,Z1867,Z1867⟩,⟨(R u56 Z2672 56),Z6644,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3776,(R (R Z7744 u28 28) u92 92),Z3776,Z3776⟩⟩,⟨⟨(R Z1123 u94 94),(R Z5024 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5628 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6881,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4076 u78 78),Z7843,(R Z4076 u78 78),(R Z4076 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4130 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R Z5060 u84 84),Z1182,Z1182⟩,⟨Z2210,Z5673,Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z7009,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4400,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1582,(R (R Z5174 u84 84) u117 117),Z1582,Z1582⟩,⟨(R u126 Z2377 126),(R Z5833 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z7396 u55 55),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),(R Z4607 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1816,Z5301,Z1816,Z1816⟩,⟨(R u121 Z2548 121),Z6432,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z7634 u31 31),Z3642,Z3642⟩⟩,⟨⟨Z971,(R Z4954 u78 78),Z971,Z971⟩,⟨(R u102 Z1962 102),(R Z5542 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2725,Z6767,Z2725,Z2725⟩,⟨Z3831,(R (R Z7766 u28 28) u92 92),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4174 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5097 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2240,(R Z5698 u117 117),Z2240,Z2240⟩,⟨Z3114,(R (R Z7217 u28 28) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z367 71),Z4443,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1640,Z5222,Z1640,Z1640⟩,⟨Z2431,Z5984,Z2431,Z2431⟩,⟨Z3446,(R (R (R Z7452 u28 28) u55 55) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z758,Z4650,Z758,Z758⟩,⟨Z1832,Z5437,Z1832,Z1832⟩,⟨Z2613,Z6516,Z2613,Z2613⟩,⟨Z3707,(R (R Z7693 u28 28) u92 92),Z3707,Z3707⟩⟩,⟨⟨Z1046,(R (R Z4975 u78 78) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5568 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6829 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3868,Z7798,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5120 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2274,(R (R Z5770 u106 106) u117 117),Z2274,Z2274⟩,⟨(R u126 Z3201 126),(R (R Z7264 u31 31) u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z4485,(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R u65 Z1698 65),(R Z5243 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z6188,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3503,(R Z7513 u31 31),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,(R Z5468 u106 106),Z1854,Z1854⟩,⟨Z2659,(R Z6572 u31 31),Z2659,Z2659⟩,⟨Z3739,(R Z7729 u55 55),Z3739,Z3739⟩⟩,⟨⟨Z1087,(R Z4997 u78 78),Z1087,Z1087⟩,⟨(R u56 Z2047 56),(R Z5611 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2933 57),Z6859,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3927,Z7825,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4340,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1485,(R (R Z5152 u84 84) u106 106),Z1485,Z1485⟩,⟨Z2325,Z5800,Z2325,Z2325⟩,⟨Z3324,(R Z7342 u55 55),Z3324,Z3324⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z4568 u106 106),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨Z1765,(R Z5275 u106 106),Z1765,Z1765⟩,⟨Z2500,Z6308,Z2500,Z2500⟩,⟨Z3589,(R (R Z7591 u28 28) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4916 u78 78) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1885,(R Z5504 u117 117),Z1885,Z1885⟩,⟨(R u56 Z2678 56),(R Z6672 u55 55),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3783,(R (R Z7748 u28 28) u92 92),Z3783,Z3783⟩⟩,⟨⟨(R Z1128 u94 94),(R Z5030 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5634 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2960 121),(R Z6931 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4086 u78 78),Z7849,(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4099 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1158 71),(R Z5037 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u10 10),(R Z5643 u117 117),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6981 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4355 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1497 u94 94),(R Z5159 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2344,Z5809,Z2344,Z2344⟩,⟨Z3337,(R (R Z7360 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z656,(R Z4582 u106 106),Z656,Z656⟩,⟨Z1790,(R Z5281 u117 117),Z1790,Z1790⟩,⟨Z2505,Z6360,Z2505,Z2505⟩,⟨Z3613,(R (R (R Z7596 u28 28) u55 55) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z935,(R Z4924 u78 78),Z935,Z935⟩,⟨(R u102 Z1902 102),Z5514,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u56 Z2684 56),(R Z6705 u55 55),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3803,(R (R (R Z7753 u28 28) u55 55) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4140 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,(R Z5066 u84 84),Z1193,Z1193⟩,⟨Z2223,Z5680,Z2223,Z2223⟩,⟨(R u121 Z3048 121),Z7032,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4415,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1600,(R (R Z5183 u84 84) u117 117),Z1600,Z1600⟩,⟨(R u63 Z2404 63),Z5845,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3385,Z7436,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z5423,Z1821,Z1821⟩,⟨Z2585,Z6468,Z2585,Z2585⟩,⟨Z3651,(R (R (R Z7651 u28 28) u55 55) u92 92),Z3651,Z3651⟩⟩,⟨⟨Z980,(R Z4960 u78 78),Z980,Z980⟩,⟨(R u102 Z1969 102),Z5551,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2744 u61 61),(R (R Z6796 u28 28) u92 92),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3840,(R Z7779 u31 31),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4184 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5106 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2245,(R Z5755 u106 106),Z2245,Z2245⟩,⟨(R (R Z3123 u92 92) u122 122),(R (R Z7249 u28 28) u92 92),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨Z493,Z4451,Z493,Z493⟩,⟨(R (R Z1655 u92 92) u94 94),Z5228,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2449,Z6012,Z2449,Z2449⟩,⟨Z3456,Z7464,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z790 76),Z4666,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1837,Z5445,Z1837,Z1837⟩,⟨Z2642,(R Z6529 u55 55),Z2642,Z2642⟩,⟨Z3715,Z7705,Z3715,Z3715⟩⟩,⟨⟨Z1070,(R Z4983 u78 78),Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z5588 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6840 u28 28) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3877,Z7804,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z268,(R Z4240 u117 117),Z268,Z268⟩,⟨Z1386,(R (R Z5128 u84 84) u106 106),Z1386,Z1386⟩,⟨Z2285,(R (R Z5779 u106 106) u117 117),Z2285,Z2285⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u55 55) u61 61) 63) u64 64),(R Z7277 u55 55),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4494,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨Z1706,Z5251,Z1706,Z1706⟩,⟨Z2484,Z6216,Z2484,Z2484⟩,⟨Z3519,(R (R Z7526 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R Z4716 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,(R Z5477 u117 117),Z1859,Z1859⟩,⟨Z2664,(R Z6592 u31 31),Z2664,Z2664⟩,⟨Z3756,(R (R (R Z7736 u28 28) u31 31) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z1101,(R (R Z5014 u78 78) u106 106),Z1101,Z1101⟩,⟨(R u102 Z2067 102),Z5619,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2941 57),Z6866,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4063 u78 78),Z7830,(R Z4063 u78 78),(R Z4063 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4108 u78 78) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1167 71),(R (R Z5043 u78 78) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z5664 u106 106),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6994 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4364,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1509 62),(R Z5165 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2348,(R Z5819 u117 117),Z2348,Z2348⟩,⟨Z3352,(R Z7376 u55 55),Z3352,Z3352⟩⟩,⟨⟨(R Z673 u10 10),Z4592,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1799,Z5287,Z1799,Z1799⟩,⟨(R u57 Z2512 57),Z6408,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,Z7623,Z3617,Z3617⟩⟩,⟨⟨Z958,(R Z4929 u78 78),Z958,Z958⟩,⟨(R u102 Z1952 102),(R Z5522 u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2700,Z6752,Z2700,Z2700⟩,⟨Z3809,(R (R Z7759 u28 28) u92 92),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4156 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1200 56),(R Z5088 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2232,Z5687,Z2232,Z2232⟩,⟨Z3071,(R (R Z7192 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),Z4424,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1604 u127 127),Z5210,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2415 63),(R Z5858 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3422,(R (R (R Z7444 u28 28) u31 31) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),Z4631,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1825,(R Z5427 u117 117),Z1825,Z1825⟩,⟨Z2599,(R (R Z6493 u28 28) u92 92),Z2599,Z2599⟩,⟨Z3665,(R Z7672 u55 55),Z3665,Z3665⟩⟩,⟨⟨(R Z992 u28 28),(R Z4966 u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1974 102),Z5557,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u62 Z2777 62),Z6810,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,(R Z7787 u31 31),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4206,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1276 121),(R Z5110 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z5761 u106 106),Z2253,Z2253⟩,⟨(R u62 Z3191 62),(R (R Z7254 u28 28) u92 92),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,Z4464,Z519,Z519⟩,⟨(R u1 Z1663 1),Z5235,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u127 127),(R Z6028 u55 55),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3471,(R Z7482 u55 55),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z803 76),Z4676,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1846,Z5449,Z1846,Z1846⟩,⟨Z2647,(R (R Z6548 u28 28) u92 92),Z2647,Z2647⟩,⟨Z3725,Z7715,Z3725,Z3725⟩⟩,⟨⟨Z1076,(R (R Z4987 u78 78) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5592,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2894 56),(R (R Z6844 u28 28) u92 92),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3881,Z7812,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4316,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1391 u92 92),(R Z5133 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2289 u106 106),Z5790,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3303 126),(R Z7289 u55 55),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z605,Z4506,Z605,Z605⟩,⟨(R Z1735 u38 38),Z5256,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2488,(R Z6260 u31 31),Z2488,Z2488⟩,⟨Z3528,(R (R Z7568 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z864,(R (R Z4908 u78 78) u84 84),Z864,Z864⟩,⟨Z1864,Z5488,Z1864,Z1864⟩,⟨Z2668,Z6616,Z2668,Z2668⟩,⟨Z3763,(R (R (R (R Z7740 u28 28) u31 31) u55 55) u92 92),Z3763,Z3763⟩⟩,⟨⟨Z1109,(R (R Z5019 u78 78) u106 106),Z1109,Z1109⟩,⟨(R Z2081 u120 120),Z5625,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6874,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4068 u78 78),(R Z7836 u55 55),(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4121 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1174 71),(R (R Z5052 u78 78) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,(R (R Z5668 u106 106) u117 117),Z2204,Z2204⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6999 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4388,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1520 62),(R Z5170 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),Z5826,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,(R Z7391 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R Z677 u10 10),Z4600,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1813,Z5296,Z1813,Z1813⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7631 u55 55),Z3632,Z3632⟩⟩,⟨⟨(R Z967 u84 84),(R Z4935 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1956 102),Z5527,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2716 u84 84),Z6758,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3828,(R (R Z7763 u28 28) u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5094 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2237,Z5693,Z2237,Z2237⟩,⟨(R (R Z3097 u28 28) u64 64),Z7198,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4435,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5215,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2423,Z5968,Z2423,Z2423⟩,⟨Z3428,(R (R Z7449 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4642,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,Z5434,Z1829,Z1829⟩,⟨(R Z2610 u122 122),Z6504,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3691,(R (R Z7689 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z1038,(R Z4971 u78 78),Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z5564,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),Z6823,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,(R Z7792 u31 31),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4220,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R (R Z5117 u84 84) u106 106),Z1341,Z1341⟩,⟨(R Z2264 u12 12),(R Z5766 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3195 126),(R Z7261 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z545 u73 73),Z4478,(R Z545 u73 73),(R Z545 u73 73)⟩,⟨(R u65 Z1692 65),Z5240,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6076,Z2463,Z2463⟩,⟨Z3498,Z7497,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,(R Z5465 u106 106),Z1850,Z1850⟩,⟨Z2655,(R (R Z6564 u28 28) u92 92),Z2655,Z2655⟩,⟨Z3735,(R Z7726 u55 55),Z3735,Z3735⟩⟩,⟨⟨Z1081,(R Z4994 u78 78),Z1081,Z1081⟩,⟨Z2024,(R Z5608 u106 106),Z2024,Z2024⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R Z6855 u31 31) u55 55),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,⟨Z3885,(R Z7822 u55 55),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4332 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5149 u84 84) u106 106),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2318 u61 61),Z5796,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3318,(R Z7306 u55 55),Z3318,Z3318⟩⟩,⟨⟨Z621,(R Z4560 u106 106),Z621,Z621⟩,⟨(R u102 Z1744 102),(R Z5271 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2495,Z6280,Z2495,Z2495⟩,⟨Z3572,(R (R (R Z7588 u28 28) u31 31) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4913 u78 78) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1868,(R Z5495 u117 117),Z1868,Z1868⟩,⟨(R u56 Z2673 56),Z6648,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3778,(R (R Z7745 u28 28) u92 92),Z3778,Z3778⟩⟩,⟨⟨(R Z1124 u94 94),(R (R Z5025 u78 78) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z5630,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z6882 u55 55),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4082 u78 78) u106 106),Z7844,(R (R Z4082 u78 78) u106 106),(R (R Z4082 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4132 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1183,(R Z5061 u84 84),Z1183,Z1183⟩,⟨Z2212,Z5674,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z7012,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4403,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1584,(R Z5176 u84 84),Z1584,Z1584⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5838,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3376,(R (R Z7413 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),Z4614,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R Z5303 u117 117),Z1817,Z1817⟩,⟨Z2560,Z6440,Z2560,Z2560⟩,⟨Z3644,(R (R Z7645 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z973,(R (R Z4956 u78 78) u106 106),Z973,Z973⟩,⟨(R u102 Z1963 102),(R Z5544 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2726,(R (R Z6769 u28 28) u92 92),Z2726,Z2726⟩,⟨Z3832,(R (R (R Z7767 u28 28) u55 55) u92 92),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4175 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5098 u84 84) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2241,Z5700,Z2241,Z2241⟩,⟨(R Z3118 u122 122),(R Z7237 u55 55),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4446,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1641,Z5223,Z1641,Z1641⟩,⟨Z2432,Z5988,Z2432,Z2432⟩,⟨Z3449,(R Z7456 u31 31),Z3449,Z3449⟩⟩,⟨⟨Z774,Z4654,Z774,Z774⟩,⟨Z1833,Z5438,Z1833,Z1833⟩,⟨Z2623,Z6520,Z2623,Z2623⟩,⟨Z3708,(R (R Z7694 u28 28) u92 92),Z3708,Z3708⟩⟩,⟨⟨Z1049,(R Z4977 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5570,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6832,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3873,Z7799,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4228,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1378,(R Z5121 u84 84),Z1378,Z1378⟩,⟨(R u76 Z2275 76),(R Z5772 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3202 126),Z7265,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4486,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1700 65),Z5245,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2478 u64 64),Z6192,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3505,Z7517,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1855,(R (R Z5469 u106 106) u117 117),Z1855,Z1855⟩,⟨Z2660,(R Z6576 u31 31),Z2660,Z2660⟩,⟨Z3741,(R Z7732 u55 55),Z3741,Z3741⟩⟩,⟨⟨Z1088,(R (R Z4998 u78 78) u117 117),Z1088,Z1088⟩,⟨(R Z2052 u38 38),(R Z5612 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2935 57),Z6860,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4051 u78 78) u84 84),(R Z7826 u55 55),(R (R Z4051 u78 78) u84 84),(R (R Z4051 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1487,(R (R (R Z5153 u84 84) u106 106) u117 117),Z1487,Z1487⟩,⟨Z2334,Z5802,Z2334,Z2334⟩,⟨Z3326,(R (R (R Z7353 u28 28) u31 31) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R Z4570 u106 106),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨Z1773,Z5277,Z1773,Z1773⟩,⟨Z2501,(R Z6316 u31 31),Z2501,Z2501⟩,⟨Z3591,(R (R Z7592 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R (R Z4917 u78 78) u84 84) u117 117),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z1893 u38 38),Z5509,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 Z2679 56),Z6680,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3784,(R (R Z7749 u28 28) u92 92),Z3784,Z3784⟩⟩,⟨⟨Z1129,(R Z5031 u78 78),Z1129,Z1129⟩,⟨(R (R Z2131 u73 73) u106 106),Z5636,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u121 Z2961 121),Z6943,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4087 u78 78),(R Z7850 u55 55),(R Z4087 u78 78),(R Z4087 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4100 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),(R (R Z5038 u78 78) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2162 u10 10),Z5645,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6982 u28 28) u92 92),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4356 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1498 u94 94),(R Z5160 u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2345,(R Z5812 u117 117),Z2345,Z2345⟩,⟨Z3339,(R (R (R Z7361 u28 28) u55 55) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z661,(R Z4583 u106 106),Z661,Z661⟩,⟨Z1791,Z5283,Z1791,Z1791⟩,⟨Z2506,(R Z6368 u31 31),Z2506,Z2506⟩,⟨Z3614,(R (R Z7604 u31 31) u55 55),Z3614,Z3614⟩⟩,⟨⟨Z938,(R Z4925 u78 78),Z938,Z938⟩,⟨Z1908,Z5515,Z1908,Z1908⟩,⟨(R u56 Z2685 56),(R (R Z6721 u28 28) u92 92),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3805,(R (R Z7754 u28 28) u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4142 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1195 56),(R Z5067 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2224,Z5681,Z2224,Z2224⟩,⟨(R u121 Z3058 121),(R Z7033 u55 55),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4416,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1601 u127 127),(R Z5185 u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u63 Z2407 63),(R Z5848 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3386,Z7437,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z4624,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,Z5424,Z1822,Z1822⟩,⟨Z2586,Z6472,Z2586,Z2586⟩,⟨Z3653,(R (R Z7659 u31 31) u55 55),Z3653,Z3653⟩⟩,⟨⟨Z982,(R Z4961 u78 78),Z982,Z982⟩,⟨(R u102 Z1971 102),Z5552,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6802,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨Z3841,(R Z7780 u31 31),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z164,Z4196,Z164,Z164⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5107 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2247,(R Z5756 u106 106),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7250 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4455 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1656 u94 94),Z5230,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2450 u127 127),Z6016,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3458,Z7465,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z791 76),Z4667,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1838,Z5446,Z1838,Z1838⟩,⟨Z2643,(R (R (R Z6533 u28 28) u31 31) u92 92),Z2643,Z2643⟩,⟨Z3716,Z7708,Z3716,Z3716⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4984 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),Z5589,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6841 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3878,Z7808,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4246,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1388 u92 92),(R Z5129 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2286 76),(R Z5781 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7283,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4496,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨Z2485,Z6224,Z2485,Z2485⟩,⟨Z3522,(R (R Z7528 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4904 u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z5482,Z1860,Z1860⟩,⟨Z2665,(R Z6596 u31 31),Z2665,Z2665⟩,⟨Z3759,(R (R (R Z7737 u28 28) u31 31) u92 92),Z3759,Z3759⟩⟩,⟨⟨Z1103,(R (R Z5015 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u102 Z2069 102),Z5620,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z2945 57),Z6867,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4064 u78 78),(R Z7831 u55 55),(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4114 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1169 71),(R Z5045 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R Z5665 u106 106),Z2196,Z2196⟩,⟨(R u57 Z3020 57),(R (R Z6996 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4371,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1510 62),(R Z5166 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2351 62),Z5821,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,Z7378,Z3353,Z3353⟩⟩,⟨⟨(R Z674 u10 10),Z4594,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1802,(R Z5288 u117 117),Z1802,Z1802⟩,⟨(R u57 Z2518 57),(R (R Z6409 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z7627,Z3618,Z3618⟩⟩,⟨⟨Z961,(R Z4930 u78 78),Z961,Z961⟩,⟨(R u102 Z1953 102),Z5523,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2706,Z6753,Z2706,Z2706⟩,⟨Z3823,(R (R Z7760 u28 28) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R Z4160 u84 84),Z88,Z88⟩,⟨(R u56 Z1201 56),(R Z5089 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2233,Z5688,Z2233,Z2233⟩,⟨(R Z3092 u64 64),(R Z7193 u31 31),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4430 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1605 u127 127),(R Z5212 u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2417 63),(R Z5864 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3424,(R (R Z7445 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z4632,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,Z5429,Z1826,Z1826⟩,⟨Z2602,(R (R Z6496 u28 28) u92 92),Z2602,Z2602⟩,⟨Z3670,Z7680,Z3670,Z3670⟩⟩,⟨⟨(R Z995 u28 28),(R Z4967 u78 78),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u102 Z1975 102),Z5560,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 Z2781 62),Z6814,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3860,(R Z7788 u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4208,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u121 Z1279 121),(R (R Z5111 u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z5762 u106 106),Z2254,Z2254⟩,⟨(R u62 Z3192 62),(R (R Z7255 u28 28) u92 92),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4474 u106 106),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1666 1),(R Z5237 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6044,Z2454,Z2454⟩,⟨Z3472,Z7484,Z3472,Z3472⟩⟩,⟨⟨(R Z808 u78 78),(R Z4679 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1847,(R Z5450 u117 117),Z1847,Z1847⟩,⟨Z2648,(R (R Z6552 u28 28) u92 92),Z2648,Z2648⟩,⟨Z3729,(R Z7717 u55 55),Z3729,Z3729⟩⟩,⟨⟨Z1077,(R Z4989 u78 78),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z5593,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u56 Z2897 56),(R (R Z6845 u28 28) u92 92),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3882,Z7813,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z4319,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R Z1392 u92 92),(R (R Z5134 u84 84) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z5791,Z2295,Z2295⟩,⟨(R u126 Z3306 126),(R Z7291 u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,Z4508,Z609,Z609⟩,⟨(R Z1738 u38 38),(R Z5268 u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2489,Z6268,Z2489,Z2489⟩,⟨Z3531,(R (R Z7578 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z877,(R (R Z4909 u78 78) u84 84),Z877,Z877⟩,⟨Z1865,Z5489,Z1865,Z1865⟩,⟨Z2670,Z6636,Z2670,Z2670⟩,⟨Z3764,(R (R Z7741 u28 28) u92 92),Z3764,Z3764⟩⟩,⟨⟨Z1114,(R Z5022 u78 78),Z1114,Z1114⟩,⟨Z2083,Z5626,Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z6876,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4071 u78 78),Z7838,(R Z4071 u78 78),(R Z4071 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4122 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1175 71),(R Z5058 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z5670 u106 106),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z7000 u28 28) u55 55) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4391,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1580,(R Z5172 u84 84),Z1580,Z1580⟩,⟨(R u62 Z2364 62),(R Z5828 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,Z7393,Z3372,Z3372⟩⟩,⟨⟨(R Z678 u10 10),Z4602,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1814,Z5298,Z1814,Z1814⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7632 u55 55),Z3633,Z3633⟩⟩,⟨⟨(R Z968 u84 84),(R Z4952 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1957 102),(R Z5528 u117 117),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6761,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3829,(R (R Z7764 u28 28) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5095 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2238,(R Z5694 u117 117),Z2238,Z2238⟩,⟨Z3103,Z7199,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z365 71),Z4439,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5218 u117 117),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2428,Z5972,Z2428,Z2428⟩,⟨Z3430,(R (R Z7450 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4643,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,Z5435,Z1830,Z1830⟩,⟨(R Z2611 u122 122),Z6508,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3692,(R (R Z7690 u28 28) u92 92),Z3692,Z3692⟩⟩,⟨⟨Z1041,(R Z4972 u78 78),Z1041,Z1041⟩,⟨(R u7 Z1984 7),Z5566,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6826,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3864,(R (R Z7793 u31 31) u55 55),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4223,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,(R Z5118 u84 84),Z1355,Z1355⟩,⟨(R Z2267 u12 12),(R Z5768 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3197 126),(R Z7262 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4480,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R u65 Z1694 65),Z5241,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6084,Z2472,Z2472⟩,⟨Z3500,(R Z7503 u31 31),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z828 1),(R Z4695 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1851,(R Z5466 u106 106),Z1851,Z1851⟩,⟨Z2656,(R (R (R Z6565 u28 28) u55 55) u92 92),Z2656,Z2656⟩,⟨Z3737,Z7727,Z3737,Z3737⟩⟩,⟨⟨Z1082,(R Z4995 u78 78),Z1082,Z1082⟩,⟨Z2030,(R Z5609 u106 106),Z2030,Z2030⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),Z6856,(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,⟨Z3886,Z7823,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4334,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5150 u84 84) u106 106),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2319 u61 61),Z5797,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3319,(R (R Z7322 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z641,(R Z4562 u106 106),Z641,Z641⟩,⟨(R u102 Z1750 102),(R Z5272 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2497,Z6284,Z2497,Z2497⟩,⟨Z3575,(R (R Z7589 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z897,(R (R Z4914 u78 78) u84 84),Z897,Z897⟩,⟨Z1869,Z5497,Z1869,Z1869⟩,⟨Z2675,(R Z6652 u55 55),Z2675,Z2675⟩,⟨Z3780,(R (R Z7746 u28 28) u92 92),Z3780,Z3780⟩⟩,⟨⟨(R Z1126 u94 94),(R Z5027 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2121 121),Z5632,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2958 121),(R Z6883 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4083 u78 78) u106 106),(R Z7845 u55 55),(R (R Z4083 u78 78) u106 106),(R (R Z4083 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4136 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R (R Z5063 u84 84) u106 106),Z1187,Z1187⟩,⟨Z2217,Z5675,Z2217,Z2217⟩,⟨(R u57 Z3034 57),Z7020,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4404,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1585,(R Z5178 u84 84),Z1585,Z1585⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5839 u117 117),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),Z4615,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨Z2576,(R Z6445 u55 55),Z2576,Z2576⟩,⟨Z3645,(R (R Z7646 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z974,(R Z4957 u78 78),Z974,Z974⟩,⟨(R u102 Z1965 102),(R Z5545 u106 106),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2740 u55 55) u61 61),Z6771,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3833,(R (R (R Z7768 u28 28) u55 55) u92 92),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,(R Z5100 u84 84),Z1235,Z1235⟩,⟨Z2242,(R Z5703 u117 117),Z2242,Z2242⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7238 u28 28) u92 92),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z4447,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1652,(R Z5225 u106 106),Z1652,Z1652⟩,⟨Z2434,(R (R Z5992 u28 28) u92 92),Z2434,Z2434⟩,⟨Z3451,(R Z7457 u31 31),Z3451,Z3451⟩⟩,⟨⟨(R Z779 u12 12),Z4655,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,(R Z5439 u117 117),Z1834,Z1834⟩,⟨(R Z2634 u55 55),Z6524,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3710,(R (R Z7695 u28 28) u92 92),Z3710,Z3710⟩⟩,⟨⟨Z1051,(R Z4979 u78 78),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z5575,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6835,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3874,Z7800,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4235,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1379,(R Z5122 u84 84),Z1379,Z1379⟩,⟨Z2276,(R Z5774 u106 106),Z2276,Z2276⟩,⟨(R u126 Z3207 126),Z7268,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4488,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1701 65),(R Z5248 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),(R (R Z6196 u28 28) u92 92),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,(R Z5471 u106 106),Z1856,Z1856⟩,⟨Z2661,(R Z6580 u31 31),Z2661,Z2661⟩,⟨Z3750,(R (R (R Z7733 u28 28) u31 31) u92 92),Z3750,Z3750⟩⟩,⟨⟨Z1098,(R Z5000 u78 78),Z1098,Z1098⟩,⟨(R u102 Z2057 102),(R (R Z5613 u106 106) u117 117),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2936 57),Z6861,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4055 u78 78),Z7827,(R Z4055 u78 78),(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4343,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1490,(R (R Z5155 u84 84) u106 106),Z1490,Z1490⟩,⟨Z2336,(R Z5803 u117 117),Z2336,Z2336⟩,⟨Z3328,(R (R Z7355 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u73 73),(R Z4571 u106 106),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1787,Z5278,Z1787,Z1787⟩,⟨Z2502,Z6324,Z2502,Z2502⟩,⟨Z3593,(R (R Z7593 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨Z917,(R (R Z4919 u78 78) u84 84),Z917,Z917⟩,⟨(R Z1894 u38 38),(R Z5511 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2681,Z6684,Z2681,Z2681⟩,⟨Z3787,(R (R Z7750 u28 28) u92 92),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z1132 7),(R (R Z5032 u78 78) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,Z5638,Z2157,Z2157⟩,⟨(R u121 Z2962 121),(R Z6950 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4088 u78 78),(R Z7851 u55 55),(R Z4088 u78 78),(R Z4088 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4103 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),(R Z5040 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z5648 u117 117),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6983 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1499,(R (R Z5161 u84 84) u117 117),Z1499,Z1499⟩,⟨Z2346,Z5817,Z2346,Z2346⟩,⟨Z3341,(R Z7367 u31 31),Z3341,Z3341⟩⟩,⟨⟨Z666,(R Z4584 u106 106),Z666,Z666⟩,⟨Z1793,Z5285,Z1793,Z1793⟩,⟨Z2507,Z6404,Z2507,Z2507⟩,⟨Z3615,Z7605,Z3615,Z3615⟩⟩,⟨⟨Z940,(R (R Z4927 u78 78) u106 106),Z940,Z940⟩,⟨(R Z1923 u117 117),Z5516,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2694,Z6729,Z2694,Z2694⟩,⟨Z3806,(R (R Z7757 u28 28) u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4150 u84 84) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 Z1197 56),(R Z5068 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2226,Z5682,Z2226,Z2226⟩,⟨(R u121 Z3059 121),(R Z7179 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4422,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1602 u127 127),(R (R Z5188 u84 84) u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2408,(R Z5853 u117 117),Z2408,Z2408⟩,⟨Z3388,Z7440,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4627,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,Z5425,Z1823,Z1823⟩,⟨Z2590,Z6476,Z2590,Z2590⟩,⟨Z3661,Z7663,Z3661,Z3661⟩⟩,⟨⟨Z986,(R (R Z4962 u78 78) u117 117),Z986,Z986⟩,⟨(R u102 Z1972 102),Z5553,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2772,(R (R Z6808 u28 28) u92 92),Z2772,Z2772⟩,⟨Z3854,(R (R Z7781 u31 31) u55 55),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4200,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5108 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2248,(R (R Z5757 u106 106) u117 117),Z2248,Z2248⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7252 u28 28) u92 92),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4462,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1658 u92 92) u94 94),(R Z5231 u117 117),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨(R Z2451 u127 127),Z6020,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3469,(R Z7478 u55 55),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z801 76),Z4668,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1839,Z5447,Z1839,Z1839⟩,⟨Z2645,(R (R (R Z6536 u28 28) u31 31) u92 92),Z2645,Z2645⟩,⟨Z3719,Z7713,Z3719,Z3719⟩⟩,⟨⟨(R Z1073 u117 117),(R Z4985 u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2016 71),Z5590,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2890 56),(R (R Z6842 u28 28) u92 92),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨Z3879,Z7810,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4247,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1389 u92 92),(R Z5131 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2287 76),(R (R Z5784 u106 106) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u55 55) u61 61) 63) u64 64),(R Z7286 u55 55),(R (R u63 (R (R (R Z3235 u31 31) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4499 u117 117),Z599,Z599⟩,⟨Z1726,Z5253,Z1726,Z1726⟩,⟨Z2486,Z6248,Z2486,Z2486⟩,⟨Z3524,(R (R Z7529 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4906 u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1861,Z5483,Z1861,Z1861⟩,⟨Z2666,(R (R Z6597 u31 31) u55 55),Z2666,Z2666⟩,⟨Z3760,(R (R (R Z7738 u28 28) u31 31) u92 92),Z3760,Z3760⟩⟩,⟨⟨Z1105,(R (R Z5016 u78 78) u106 106),Z1105,Z1105⟩,⟨(R u102 Z2071 102),(R Z5621 u117 117),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2946 57),(R Z6868 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4066 u78 78),(R Z7832 u55 55),(R Z4066 u78 78),(R Z4066 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4115 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R (R Z5047 u78 78) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2197,(R Z5666 u106 106),Z2197,Z2197⟩,⟨(R u57 Z3021 57),(R (R Z6997 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4376,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1515 62),(R Z5167 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2354 62),Z5823,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,Z7381,Z3355,Z3355⟩⟩,⟨⟨(R Z675 u10 10),Z4596,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1805,Z5290,Z1805,Z1805⟩,⟨(R u57 Z2522 57),(R (R Z6412 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3619,Z7628,Z3619,Z3619⟩⟩,⟨⟨(R Z964 u84 84),(R Z4932 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1954 102),Z5525,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6754 u28 28) u92 92),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3826,(R (R Z7761 u28 28) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1203,(R Z5090 u84 84),Z1203,Z1203⟩,⟨Z2234,(R Z5689 u117 117),Z2234,Z2234⟩,⟨(R (R Z3093 u28 28) u64 64),Z7195,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4431 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R u63 Z2418 63),Z5956,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3425,(R (R Z7446 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4635 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5431,Z1827,Z1827⟩,⟨(R Z2607 u122 122),(R Z6497 u31 31),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3689,(R Z7684 u55 55),Z3689,Z3689⟩⟩,⟨⟨Z1023,(R (R Z4969 u78 78) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1976 102),Z5561,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6815,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3861,(R Z7789 u31 31),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R Z4216 u106 106),Z194,Z194⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5113 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2256,(R Z5763 u106 106),Z2256,Z2256⟩,⟨(R u62 Z3193 62),(R (R (R Z7256 u28 28) u55 55) u92 92),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4476 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1672 1),Z5238,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z6060,Z2459,Z2459⟩,⟨Z3475,(R Z7487 u55 55),Z3475,Z3475⟩⟩,⟨⟨Z811,(R Z4680 u117 117),Z811,Z811⟩,⟨Z1848,Z5452,Z1848,Z1848⟩,⟨Z2649,(R (R Z6556 u28 28) u92 92),Z2649,Z2649⟩,⟨Z3732,Z7723,Z3732,Z3732⟩⟩,⟨⟨Z1078,(R (R Z4992 u78 78) u106 106),Z1078,Z1078⟩,⟨(R u71 Z2022 71),(R Z5594 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R Z6846 u28 28) u92 92),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,⟨Z3883,(R Z7814 u55 55),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4322,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1447,(R Z5136 u84 84),Z1447,Z1447⟩,⟨Z2310,(R Z5792 u117 117),Z2310,Z2310⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7292 u55 55),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z615,(R Z4554 u106 106),Z615,Z615⟩,⟨(R u102 Z1739 102),(R Z5269 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2490,Z6272,Z2490,Z2490⟩,⟨Z3534,Z7584,Z3534,Z3534⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4911 u78 78) u84 84) u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1866,(R Z5490 u117 117),Z1866,Z1866⟩,⟨(R u56 Z2671 56),Z6640,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3775,(R (R Z7743 u28 28) u92 92),Z3775,Z3775⟩⟩,⟨⟨Z1115,(R Z5023 u78 78),Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z5627,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z6879,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4074 u78 78),(R Z7839 u55 55),(R Z4074 u78 78),(R Z4074 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1177,(R Z5059 u84 84),Z1177,Z1177⟩,⟨Z2209,Z5672,Z2209,Z2209⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7008 u31 31) u55 55),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z334,Z4396,Z334,Z334⟩,⟨Z1581,(R Z5173 u84 84),Z1581,Z1581⟩,⟨(R u62 Z2367 62),Z5830,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,(R Z7394 u55 55),Z3373,Z3373⟩⟩,⟨⟨Z705,Z4604,Z705,Z705⟩,⟨Z1815,(R Z5299 u117 117),Z1815,Z1815⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R (R Z7633 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z969,(R Z4953 u78 78),Z969,Z969⟩,⟨(R u102 Z1961 102),Z5530,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6766,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3830,(R (R (R Z7765 u28 28) u55 55) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5096 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2239,Z5696,Z2239,Z2239⟩,⟨Z3105,(R Z7201 u55 55),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z366 71),Z4442,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5220,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2429,Z5980,Z2429,Z2429⟩,⟨Z3441,(R (R Z7451 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),Z4644,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5436,Z1831,Z1831⟩,⟨(R Z2612 u122 122),Z6512,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3696,(R (R Z7692 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨Z1044,(R Z4974 u78 78),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5567,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),Z6827,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,(R (R Z7796 u31 31) u55 55),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4224,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5119 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2273,(R Z5769 u106 106),Z2273,Z2273⟩,⟨(R u126 Z3198 126),(R Z7263 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z4484,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R u65 Z1695 65),Z5242,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z6172,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3501,(R (R Z7512 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R Z4696 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1852,(R Z5467 u106 106),Z1852,Z1852⟩,⟨Z2658,(R (R (R Z6568 u28 28) u55 55) u92 92),Z2658,Z2658⟩,⟨Z3738,Z7728,Z3738,Z3738⟩⟩,⟨⟨Z1084,(R Z4996 u78 78),Z1084,Z1084⟩,⟨(R u56 Z2038 56),(R Z5610 u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6858,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3923,Z7824,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4336,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1484,(R (R Z5151 u84 84) u106 106),Z1484,Z1484⟩,⟨(R Z2320 u61 61),(R Z5798 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3322,(R (R Z7333 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R Z4564 u106 106),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z5273 u106 106) u117 117),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2498,(R Z6292 u55 55),Z2498,Z2498⟩,⟨Z3579,(R (R Z7590 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4915 u78 78) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R u56 Z2677 56),Z6656,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3782,(R (R (R Z7747 u28 28) u55 55) u92 92),Z3782,Z3782⟩⟩,⟨⟨(R Z1127 u94 94),(R Z5029 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z5633,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),(R Z6916 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4084 u78 78) u106 106),(R Z7848 u55 55),(R (R Z4084 u78 78) u106 106),(R (R Z4084 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4138 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 Z1189 56),(R Z5064 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2220,(R Z5676 u117 117),Z2220,Z2220⟩,⟨(R u121 Z3046 121),(R Z7021 u55 55),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4407 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1590,(R (R Z5179 u84 84) u117 117),Z1590,Z1590⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3382,(R Z7433 u55 55),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4616,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,(R Z5308 u117 117),Z1819,Z1819⟩,⟨Z2581,Z6452,Z2581,Z2581⟩,⟨Z3647,(R (R Z7648 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z976,(R Z4958 u78 78),Z976,Z976⟩,⟨(R u102 Z1966 102),(R Z5546 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6778 u55 55),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3835,(R Z7769 u31 31),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,(R Z4182 u84 84),Z141,Z141⟩,⟨(R u57 Z1248 57),(R Z5102 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z5753 u106 106),Z2243,Z2243⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z7247 u55 55),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z4448,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5226,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2440,Z6004,Z2440,Z2440⟩,⟨Z3452,(R Z7458 u31 31),Z3452,Z3452⟩⟩,⟨⟨(R Z780 u12 12),(R Z4659 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1835,Z5441,Z1835,Z1835⟩,⟨(R Z2635 u55 55),Z6525,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3712,(R (R (R Z7696 u28 28) u55 55) u92 92),Z3712,Z3712⟩⟩,⟨⟨Z1054,(R (R Z4981 u78 78) u106 106),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z5579,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6837,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3875,Z7801,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4236,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1384,(R (R Z5123 u84 84) u117 117),Z1384,Z1384⟩,⟨(R u76 Z2277 76),(R (R Z5775 u106 106) u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7271 u55 55),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4490,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u65 Z1703 65),Z5249,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,(R Z6200 u31 31),Z2481,Z2481⟩,⟨Z3510,(R (R (R Z7522 u28 28) u31 31) u92 92),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z849 65),(R Z4713 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z5474,Z1857,Z1857⟩,⟨Z2662,(R Z6584 u31 31),Z2662,Z2662⟩,⟨Z3753,(R (R (R Z7734 u28 28) u31 31) u92 92),Z3753,Z3753⟩⟩,⟨⟨Z1099,(R (R Z5012 u78 78) u106 106),Z1099,Z1099⟩,⟨(R u102 Z2058 102),(R Z5615 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4056 u78 78),Z7828,(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4344,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1495 u94 94),(R Z5157 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2339,Z5805,Z2339,Z2339⟩,⟨Z3333,(R (R Z7357 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z654,(R (R Z4575 u106 106) u117 117),Z654,Z654⟩,⟨Z1788,Z5279,Z1788,Z1788⟩,⟨Z2503,Z6332,Z2503,Z2503⟩,⟨Z3594,(R (R Z7594 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z922,(R Z4922 u78 78),Z922,Z922⟩,⟨(R u102 Z1898 102),Z5512,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2682,(R Z6688 u55 55),Z2682,Z2682⟩,⟨Z3789,(R (R Z7751 u28 28) u92 92),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5034 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u10 10),(R Z5639 u117 117),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2963 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4091 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33455 ok33455)
