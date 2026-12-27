import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s18237 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1053952271081603126) (lf 155659) (lf 155659)) (node (lf 62126769446957) (lf 1044949471886704648) (lf 62126769446957) (lf 62126769446957)) (lf 6510338129) (lf 125353654517814)) (node (node (lf 1302673) (lf 1008908579166224442) (lf 1302673) (lf 1302673)) (node (lf 13624713411) (lf 127555698294832) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 10469965864)) (node (node (lf 120409073885339) (lf 1026930672914841672) (lf 120409073885339) (lf 120409073885339)) (lf 129207314768067) (lf 3162383) (lf 131951865233492)) (node (node (lf 1026915284114751620) (lf 131949449314388) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8855446076609906933904) (lf 3424615) (lf 900814488306368556))) (node (node (node (lf 1597603) (lf 119854821228598) (lf 1597603) (lf 1597603)) (node (lf 3691405347) (lf 127555698081814) (lf 3691405347) (lf 3691405347)) (lf 1603345245797105732) (lf 1008911878707740736)) (node (node (lf 5436088337) (lf 8265060184905422045248) (lf 5436088337) (lf 5436088337)) (node (lf 918844288368394372) (lf 1071984267817238596) (lf 918844288368394372) (lf 918844288368394372)) (lf 202317723467824) (lf 10469670966)) (node (node (lf 990878240020267148) (lf 1026930673049174088) (lf 990878240020267148) (lf 990878240020267148)) (lf 114912724033677) (lf 3195179) (lf 10469965926)) (node (node (lf 90068884478223274941366282) (lf 119854821326938) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510272585) (lf 3424627) (lf 8855301941074556616748))) (node (node (node (lf 73735) (lf 8412616119798322495546) (lf 73735) (lf 73735)) (node (lf 32439015923739) (lf 1044949473765752868) (lf 32439015923739) (lf 32439015923739)) (lf 1612345298024710182) (lf 123154362794068)) (node (node (lf 10403111059) (lf 1080969471202082880) (lf 10403111059) (lf 10403111059)) (lf 40136939708425) (lf 811091) (lf 105563585937472)) (node (node (lf 14966841503) (lf 1008918473160179788) (lf 14966841503) (lf 14966841503)) (lf 14027448519) (lf 3309887) (lf 102262634922024)) (node (node (lf 26941055082509) (lf 101165137092630) (lf 26941055082509) (lf 26941055082509)) (lf 121510733373595) (lf 3441021) (lf 94566053740588))) (node (node (node (lf 1269899) (lf 1053944574500307002) (lf 1269899) (lf 1269899)) (node (lf 12953575611) (lf 7674728331454972461094) (lf 12953575611) (lf 12953575611)) (lf 130857723322570) (lf 1053965467167572064)) (node (node (lf 12416376969) (lf 8043699260418551283784) (lf 12416376969) (lf 12416376969)) (lf 936859236700815496) (lf 1958079) (lf 109961632743496)) (node (node (lf 2885984291) (lf 128649974693972) (lf 2885984291) (lf 2885984291)) (lf 132505178595529) (lf 3391835) (lf 128649974677544)) (node (node (lf 7449468971) (lf 130857453969518) (lf 7449468971) (lf 7449468971)) (lf 15101305037) (lf 102263909990440) (lf 94566053888044)))) (node (node (node (node (lf 1106053) (lf 112158239719478) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 7231889365801174908940) (lf 132503030849709) (lf 132503030849709)) (lf 6510223393) (lf 9329115190)) (node (node (lf 1433739) (lf 1053944575440011322) (lf 1433739) (lf 1433739)) (node (lf 55530505150531) (lf 1071984266475061296) (lf 55530505150531) (lf 55530505150531)) (lf 13503516619794991923246) (lf 918828892453175340)) (node (node (lf 6862900449933387776138) (lf 109959216545864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8634058123378647646346) (lf 3195157) (lf 10469818454)) (node (node (lf 11678310534) (lf 123152148201558) (lf 11678310534) (lf 11678310534)) (lf 6107619411) (lf 3391851) (lf 7379535393577343860780))) (node (node (node (lf 1409392645) (lf 128650914381878) (lf 1409392645) (lf 1409392645)) (node (lf 1507476) (lf 1044949473094664218) (lf 1507476) (lf 1507476)) (lf 130307766132901) (lf 981894675969933319)) (node (node (lf 14026940557) (lf 105558888316992) (lf 14026940557) (lf 14026940557)) (node (lf 1630279) (lf 1071984268219891786) (lf 1630279) (lf 1630279)) (lf 132507057856721) (lf 131951865233462)) (node (node (lf 4228128799) (lf 1053952271081848904) (lf 4228128799) (lf 4228128799)) (lf 130305886822541) (lf 3391789) (lf 837764092583575592)) (node (node (lf 129204227498147) (lf 123153356210272) (lf 129204227498147) (lf 129204227498147)) (lf 8120967253) (lf 3252619) (lf 900814489246040108))) (node (node (node (lf 1237127) (lf 900822188109135930) (lf 1237127) (lf 1237127)) (node (lf 105015911211163) (lf 828759099599880230) (lf 105015911211163) (lf 105015911211163)) (lf 15638233288) (lf 131950455947348)) (node (node (lf 151738241949700) (lf 981890279936835648) (lf 151738241949700) (lf 151738241949700)) (lf 5436416069) (lf 958565) (lf 105563586084928)) (node (node (lf 10805829789) (lf 981896877006602316) (lf 10805829789) (lf 10805829789)) (lf 16040714443) (lf 3440961) (lf 1008911876090232872)) (node (node (lf 97318390292645) (lf 936839989810561062) (lf 97318390292645) (lf 97318390292645)) (lf 999920078253801626) (lf 3383707) (lf 8412697176895033917484))) (node (node (node (lf 42334217707533) (lf 1053944574500323386) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325087) (lf 1044946175365038118) (lf 12819325087) (lf 12819325087)) (lf 130857655943338) (lf 125353654681700)) (node (node (lf 12416458889) (lf 8855355999663247949896) (lf 12416458889) (lf 12416458889)) (lf 1044949476249731208) (lf 3195139) (lf 1008918477186793548)) (node (node (lf 11476983971) (lf 1053962166686400596) (lf 11476983971) (lf 11476983971)) (lf 114912724066449) (lf 3539291) (lf 131948912230440)) (node (node (lf 12819243183) (lf 1044923083607244808) (lf 12819243183) (lf 12819243183)) (lf 1826911) (lf 128652189450280) (lf 864793387331960886)))) (node (node (node (node (lf 1597573) (lf 125351037141046) (lf 1597573) (lf 1597573)) (node (lf 132503030833297) (lf 1044949472155140108) (lf 132503030833297) (lf 132503030833297)) (lf 123709958095056) (lf 1008908580441292858)) (node (node (lf 1695879) (lf 900825484362317888) (lf 1695879) (lf 1695879)) (node (lf 55531042086981) (lf 127557308973136) (lf 55531042086981) (lf 55531042086981)) (lf 16175194319) (lf 1026915283510263852)) (node (node (lf 88521223397525) (lf 8634058121173113978952) (lf 88521223397525) (lf 88521223397525)) (lf 51132458688525) (lf 3293463) (lf 1008926173768187994)) (node (node (lf 26940786663433) (lf 125352379449430) (lf 26940786663433) (lf 26940786663433)) (lf 6376054855) (lf 3309935) (lf 8633913990591875072044))) (node (node (node (lf 13221568645) (lf 864793388674187322) (lf 13221568645) (lf 13221568645)) (node (lf 34638307581975) (lf 127555698163744) (lf 34638307581975) (lf 34638307581975)) (lf 129757943210148) (lf 109960223457352)) (node (node (lf 14027071633) (lf 105559962058816) (lf 14027071633) (lf 14027071633)) (lf 113812943986883) (lf 1085498367919587536) (lf 102265051054138)) (node (node (lf 6375858207) (lf 1053952272021405768) (lf 6375858207) (lf 6375858207)) (lf 8707854109071898132620) (lf 3408183) (lf 94566053412904)) (node (node (lf 129205167022243) (lf 1053967665184194660) (lf 129205167022243) (lf 129205167022243)) (lf 52232909840411) (lf 3449251) (lf 900814491527741484))) (node (node (node (lf 9740205138888510980100) (lf 918836585410691130) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550750362) (lf 8781442903887011250214) (lf 12550750362) (lf 12550750362)) (lf 61030076604459) (lf 123154631229526)) (node (node (lf 1220741) (lf 8855446067257749012544) (lf 1220741) (lf 1220741)) (lf 128106595147973) (lf 1007707) (lf 918844285615964232)) (node (node (lf 12953329821) (lf 1026932873280389196) (lf 12953329821) (lf 12953329821)) (lf 8781650092566125297862) (lf 3227975) (lf 1026930672914726952)) (node (node (lf 97318390243469) (lf 101166881873968) (lf 97318390243469) (lf 97318390243469)) (lf 6241869909) (lf 10469670919) (lf 981879284820557868))) (node (node (node (lf 112711552966797) (lf 981886980193992762) (lf 112711552966797) (lf 112711552966797)) (node (lf 1441187618913386528) (lf 828759099868315690) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15906726061) (lf 128652189565034)) (node (node (lf 101165808402568) (lf 1008916274136907848) (lf 101165808402568) (lf 101165808402568)) (lf 58829979623499) (lf 3482023) (lf 1080976071224852556)) (node (node (lf 55528357437477) (lf 123152148201556) (lf 55528357437477) (lf 55528357437477)) (lf 132506252353737) (lf 3375461) (lf 123153356161064)) (node (node (lf 16040452267) (lf 7231871349203642138632) (lf 16040452267) (lf 16040452267)) (lf 12913153249393488019486) (lf 94567060373548) (lf 105558753935414)))) (node (node (node (node (lf 1335435) (lf 125351037157430) (lf 1335435) (lf 1335435)) (node (lf 1080961229026328720) (lf 1044949472692011028) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123709823778976) (lf 102263910498362)) (node (node (lf 7600842271574581133446) (lf 900825486644019264) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 125907840311491) (lf 1044943978355015748) (lf 125907840311491) (lf 125907840311491)) (lf 1080995317913600174) (lf 94568469954604)) (node (node (lf 88521223348365) (lf 1008916274539659336) (lf 88521223348365) (lf 88521223348365)) (lf 114912724082885) (lf 3211553) (lf 1053965468576858208)) (node (node (lf 1333091880732491784) (lf 8634085152666482901082) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 52232641372183) (lf 3482023) (lf 7527136367765052981292))) (node (node (node (lf 11074183301) (lf 7527172404258653405242) (lf 11074183301) (lf 11074183301)) (node (lf 1531963) (lf 1044926384021225508) (lf 1531963) (lf 1531963)) (lf 56631493189671) (lf 112159515148364)) (node (node (lf 1812127763) (lf 981890277923536960) (lf 1812127763) (lf 1812127763)) (lf 113263053914246) (lf 958563) (lf 1080966175620202554)) (node (node (lf 10671579287) (lf 1008918473160163404) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 3440955) (lf 102260219002920)) (node (node (lf 1417261) (lf 1080992561483350122) (lf 1417261) (lf 1417261)) (lf 104576584825608357357895706) (lf 3219847) (lf 94563772039212))) (node (node (node (lf 221195) (lf 981886979388637242) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 127555698212902) (lf 1564735) (lf 1564735)) (lf 13355992207350703931434) (lf 119855828107354)) (node (node (lf 10671546515) (lf 1053947873974894656) (lf 10671546515) (lf 10671546515)) (lf 128107132035269) (lf 1711434936395464764) (lf 1008916278163537992)) (node (node (lf 15100813457) (lf 119852807929940) (lf 15100813457) (lf 15100813457)) (lf 114912858317001) (lf 3490125) (lf 112155823800360)) (node (node (lf 1062944631225090188) (lf 999895882152001584) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6241820749) (lf 10470121558) (lf 1008900882584829996))) (node (node (node (lf 7527046286980775231620) (lf 8412724206189379584058) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106115624206496) (lf 127555698245674) (lf 106115624206496) (lf 106115624206496)) (lf 15906676941) (lf 10469687336)) (node (node (lf 102815008792731) (lf 1080973869248577608) (lf 102815008792731) (lf 102815008792731)) (lf 129207314784459) (lf 3227913) (lf 123155772080212)) (node (node (lf 15369281699) (lf 125352379449428) (lf 15369281699) (lf 15369281699)) (lf 8855446076609906966728) (lf 3506533) (lf 128650914381864)) (node (node (lf 1450033) (lf 1044931879700398088) (lf 1450033) (lf 1450033)) (lf 15101321375) (lf 94567329103916) (lf 109956934729782))))) (node (node (node (node (node (lf 548875) (lf 109959216431158) (lf 548875) (lf 548875)) (node (lf 35737416572945) (lf 1044957168468213768) (lf 35737416572945) (lf 35737416572945)) (lf 6510338081) (lf 128652189450294)) (node (node (lf 1433745) (lf 8634103149472806371386) (lf 1433745) (lf 1433745)) (node (lf 13624729795) (lf 1044939578966261808) (lf 13624729795) (lf 13624729795)) (lf 62129856929895) (lf 94568469413932)) (node (node (lf 102815008776339) (lf 109958008586312) (lf 102815008776339) (lf 102815008776339)) (lf 8043708269824413548682) (lf 3211535) (lf 10469965908)) (node (node (lf 56628540153895) (lf 1008926169741606998) (lf 56628540153895) (lf 56628540153895)) (lf 8855446076609772716176) (lf 3457383) (lf 981879282806997036))) (node (node (node (lf 7158066364012550996100) (lf 123153356161078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691405331) (lf 1044942875756363798) (lf 3691405331) (lf 3691405331)) (lf 1603345245797105700) (lf 105562176946240)) (node (node (lf 9731940489) (lf 918839883945574464) (lf 9731940489) (lf 9731940489)) (node (lf 1026930679425286276) (lf 1044946177512521798) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507192107241) (lf 10469687350)) (node (node (lf 990879889489035404) (lf 8634103157169387765832) (lf 990879889489035404) (lf 990879889489035404)) (lf 121510062301325) (lf 3244331) (lf 1080992563899269226)) (node (node (lf 90068884532267569981440010) (lf 1053962167626055770) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8120967255) (lf 3473779) (lf 864785694508711980))) (node (node (node (lf 188423) (lf 900822186901176378) (lf 188423) (lf 188423)) (node (lf 94905178124558541550665770) (lf 1044957170347261988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506789388489) (lf 123154631229524)) (node (node (lf 84672462880915) (lf 105561170034752) (lf 84672462880915) (lf 84672462880915)) (lf 5436416071) (lf 811059) (lf 105563585953856)) (node (node (lf 1318945) (lf 112158239801420) (lf 1318945) (lf 1318945)) (lf 14966989007) (lf 3350935) (lf 105558753935400)) (node (node (lf 11068316686594672508964) (lf 101165405528090) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 122610245001371) (lf 3473789) (lf 1008900880974135340))) (node (node (node (lf 1400971) (lf 1080966172667183162) (lf 1400971) (lf 1400971)) (node (lf 12953575599) (lf 1044942876830105638) (lf 12953575599) (lf 12953575599)) (lf 130857723322538) (lf 1080987064931844192)) (node (node (lf 10805747849) (lf 8265060189303468556360) (lf 10805747849) (lf 10805747849)) (lf 8560226109437932765320) (lf 1827007) (lf 112160655704140)) (node (node (lf 2886000675) (lf 131948912230484) (lf 2886000675) (lf 2886000675)) (lf 132506252353743) (lf 3440987) (lf 131948912214056)) (node (node (lf 4228243495) (lf 1044912088490803208) (lf 4228243495) (lf 4228243495)) (lf 15101304989) (lf 9060384808) (lf 8855491092258906521644)))) (node (node (node (node (lf 1138821) (lf 5772050486) (lf 1138821) (lf 1138821)) (node (lf 132504104607919) (lf 828759097855049740) (lf 132504104607919) (lf 132504104607919)) (lf 123710025212113) (lf 918836587893719098)) (node (node (lf 1695883) (lf 1080966173204283450) (lf 1695883) (lf 1695883)) (node (lf 46734412161093) (lf 936856486981271620) (lf 46734412161093) (lf 46734412161093)) (lf 16175194347) (lf 94568469659692)) (node (node (lf 8043492070650799079562) (lf 8265123239698251857992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8634058124478159274122) (lf 3277077) (lf 128653330301014)) (node (node (lf 95668720124038) (lf 1053965465221333078) (lf 95668720124038) (lf 95668720124038)) (lf 46734814781461) (lf 3441003) (lf 837764094328520748))) (node (node (node (lf 9463472261) (lf 131949449314358) (lf 9463472261) (lf 9463472261)) (node (lf 1343636) (lf 1044925284241145888) (lf 1343636) (lf 1343636)) (lf 128108474179749) (lf 981894675969933323)) (node (node (lf 11879456905) (lf 981890277923520576) (lf 11879456905) (lf 11879456905)) (node (lf 56630687899719) (lf 1071984268622544976) (lf 56630687899719) (lf 56630687899719)) (lf 132507057856689) (lf 10469965878)) (node (node (lf 2080595991) (lf 1080973869248725064) (lf 2080595991) (lf 2080595991)) (lf 8707854109071898132676) (lf 3457325) (lf 94563637493800)) (node (node (lf 129205167038635) (lf 1053965466160939104) (lf 129205167038635) (lf 129205167038635)) (lf 8120868937) (lf 3375481) (lf 8043681230626878980140))) (node (node (node (lf 1368199) (lf 918836584202731578) (lf 1368199) (lf 1368199)) (node (lf 12752216234) (lf 7305703377987562766374) (lf 12752216234) (lf 12752216234)) (lf 16108036296) (lf 9060679764)) (node (node (lf 1220755) (lf 8412724209487914467392) (lf 1220755) (lf 1220755)) (lf 44535120437257) (lf 958549) (lf 1053947876390813760)) (node (node (lf 12953329823) (lf 8634085144969901506636) (lf 12953329823) (lf 12953329823)) (lf 14966972615) (lf 3473729) (lf 105561169854504)) (node (node (lf 97318390292621) (lf 127554489901094) (lf 97318390292621) (lf 97318390292621)) (lf 120960977551514) (lf 123154362793995) (lf 981879283612598316))) (node (node (node (lf 9887652990688889487364) (lf 102262635151418) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 864796144299262110) (lf 1044949473899970598) (lf 864796144299262110) (lf 864796144299262110)) (lf 16175177963) (lf 128652189450342)) (node (node (lf 87970997764232) (lf 918844283200045128) (lf 87970997764232) (lf 87970997764232)) (lf 1663051) (lf 3227907) (lf 1026932875696308300)) (node (node (lf 93469629776035) (lf 1080983764853276756) (lf 93469629776035) (lf 93469629776035)) (lf 132506252353741) (lf 3318163) (lf 8053768232)) (node (node (lf 16040468655) (lf 7231862342004387381256) (lf 16040468655) (lf 16040468655)) (lf 53332690034775) (lf 131950724382760) (lf 981886979388424246)))) (node (node (node (node (lf 1335431) (lf 128649974677558) (lf 1335431) (lf 1335431)) (node (lf 132504104607889) (lf 1044926382947483668) (lf 132504104607889) (lf 132504104607889)) (lf 123709958095008) (lf 102263910350906)) (node (node (lf 1433759) (lf 8043681241621995257920) (lf 1433759) (lf 1433759)) (node (lf 55530505150469) (lf 130857454469230) (lf 55530505150469) (lf 55530505150469)) (lf 16175194287) (lf 94568469807148)) (node (node (lf 121506840682651) (lf 8855419050058031251528) (lf 121506840682651) (lf 121506840682651)) (lf 12249052440094493458500) (lf 3326231) (lf 1053962170041974874)) (node (node (lf 26940786647049) (lf 8053899350) (lf 26940786647049) (lf 26940786647049)) (lf 6376054807) (lf 3408241) (lf 8855274919476792344620))) (node (node (node (lf 10000375941) (lf 8043645209526441345082) (lf 10000375941) (lf 10000375941)) (node (lf 1396149973036711974) (lf 1044949473497317408) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 129757741613220) (lf 109960491892808)) (node (node (lf 14027202705) (lf 1053947873035190336) (lf 14027202705) (lf 14027202705)) (lf 927851487757353094) (lf 1085498367919587504) (lf 102265051070522)) (node (node (lf 10805829787) (lf 1080973869785677896) (lf 10805829787) (lf 10805829787)) (lf 8707854107422429315212) (lf 3522871) (lf 109955995058216)) (node (node (lf 6862972516324592599178) (lf 1080989262948466788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 50033349713947) (lf 3473785) (lf 918828887621337132))) (node (node (node (lf 13490069641) (lf 8633995063081749282874) (lf 13490069641) (lf 13490069641)) (node (lf 4362575931) (lf 882806693175001126) (lf 4362575931) (lf 4362575931)) (lf 13355992209000575549514) (lf 9060679766)) (node (node (lf 10537312389) (lf 1008911877701107776) (lf 10537312389) (lf 10537312389)) (lf 128107132035271) (lf 1007675) (lf 109961632448584)) (node (node (lf 15100813469) (lf 112158239932492) (lf 15100813469) (lf 15100813469)) (lf 1712209) (lf 3260743) (lf 109958008471592)) (node (node (lf 130303739076749) (lf 101166881923120) (lf 130303739076749) (lf 130303739076749)) (lf 6241869901) (lf 10470088788) (lf 1008900881376870444))) (node (node (node (lf 6346382602072256233604) (lf 8634058113476532584506) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106115288670369) (lf 7231916403891613597738) (lf 106115288670369) (lf 106115288670369)) (lf 16175177957) (lf 131950724448368)) (node (node (lf 101165808386184) (lf 1026930672914825288) (lf 101165808386184) (lf 101165808386184)) (lf 129206509478091) (lf 3547567) (lf 112160655999052)) (node (node (lf 55528088969221) (lf 1053965465221333076) (lf 55528088969221) (lf 55528088969221)) (lf 123709085524113) (lf 3391845) (lf 1053967664244621352)) (node (node (lf 12819226791) (lf 7305658325498614562824) (lf 12819226791) (lf 12819226791)) (lf 123710025195727) (lf 1008900883591462956) (lf 105561169854518)))) (node (node (node (node (lf 1597579) (lf 128649974693942) (lf 1597579) (lf 1597579)) (node (lf 1080969475564880016) (lf 6494001593950499291158) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 6913040483) (lf 105562176651328)) (node (node (lf 1187857) (lf 918839882737614912) (lf 1187857) (lf 1187857)) (node (lf 125907840344261) (lf 1044946177378304068) (lf 125907840344261) (lf 125907840344261)) (lf 202317723713616) (lf 105563585773622)) (node (node (lf 720662262378037388) (lf 8634085142770878251080) (lf 720662262378037388) (lf 720662262378037388)) (lf 121510062301387) (lf 3408169) (lf 123155772276832)) (node (node (lf 1400875) (lf 1008926171352268890) (lf 1400875) (lf 1400875)) (lf 6510272597) (lf 3539313) (lf 864785692092792876))) (node (node (node (lf 13221666949) (lf 900822185693216826) (lf 13221666949) (lf 13221666949)) (node (lf 33539064487963) (lf 7231916400593078714404) (lf 33539064487963) (lf 33539064487963)) (lf 61029808136231) (lf 9060401236)) (node (node (lf 5570224147) (lf 1008911876090413120) (lf 5570224147) (lf 5570224147)) (lf 1646665) (lf 958547) (lf 102265051349050)) (node (node (lf 12819095707) (lf 1053954470104957004) (lf 12819095707) (lf 12819095707)) (lf 7449747535) (lf 3473723) (lf 981886979388424232)) (node (node (lf 26941055131661) (lf 792708309462679560) (lf 26941055131661) (lf 26941055131661)) (lf 104576584816600607743361050) (lf 3375485) (lf 1008900880974118956))) (node (node (node (lf 352267) (lf 1008908577555513402) (lf 352267) (lf 352267)) (node (lf 35738356244535) (lf 1044939578295173158) (lf 35738356244535) (lf 35738356244535)) (lf 131407546245291) (lf 119856096542810)) (node (node (lf 86871553228934) (lf 1080969471739166784) (lf 86871553228934) (lf 86871553228934)) (lf 114912455598217) (lf 1941725) (lf 1026930676673052744)) (node (node (lf 15101075617) (lf 123151745466452) (lf 15101075617) (lf 15101075617)) (lf 123709085573325) (lf 3473749) (lf 112158239719464)) (node (node (lf 1062946280693858444) (lf 127555160940592) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101305051) (lf 123155772399712) (lf 8634103141776224976940))) (node (node (node (lf 81605370723245044590002182) (lf 1008908577958264890) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115221553312) (lf 1044942877098541098) (lf 106115221553312) (lf 106115221553312)) (lf 15906676909) (lf 119857237147688)) (node (node (lf 120407194837147) (lf 109959216529480) (lf 120407194837147) (lf 120407194837147)) (lf 120410416439491) (lf 3260681) (lf 125354795368532)) (node (node (lf 11611185285) (lf 8053899348) (lf 11611185285) (lf 11611185285)) (lf 8265082710607389065360) (lf 3539301) (lf 131949449314344)) (node (node (lf 62126769446959) (lf 127555697967112) (lf 62126769446959) (lf 62126769446959)) (lf 14967070927) (lf 102263909990454) (lf 981894675969933366))))) (node (node (node (node (node (lf 548883) (lf 112155823800374) (lf 548883) (lf 548883)) (node (lf 62126769446953) (lf 828753600296828940) (lf 62126769446953) (lf 62126769446953)) (lf 53332689952801) (lf 131950724382774)) (node (node (lf 1695889) (lf 1026922977675739194) (lf 1695889) (lf 1695889)) (node (lf 111063963566275) (lf 1044943977012838448) (lf 111063963566275) (lf 111063963566275)) (lf 62129856897103) (lf 837764099160358956)) (node (node (lf 120409073901723) (lf 1053952271081717832) (lf 120409073901723) (lf 120409073901723)) (lf 8634004080183119200394) (lf 3244303) (lf 123155772080214)) (node (node (lf 95668720124038) (lf 119854821228630) (lf 95668720124038) (lf 95668720124038)) (lf 5839167571) (lf 3539303) (lf 1080958476085542956))) (node (node (node (lf 872488965) (lf 125352379449398) (lf 872488965) (lf 872488965)) (node (lf 12416491669) (lf 1044949472826228758) (lf 12416491669) (lf 12416491669)) (lf 13134604253569890156580) (lf 109960223162440)) (node (node (lf 10805715085) (lf 8633995066380284166208) (lf 10805715085) (lf 10805715085)) (node (lf 1026932878448541828) (lf 1044949476047454278) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507192107217) (lf 119857237147702)) (node (node (lf 1302559) (lf 8855464086054305038408) (lf 1302559) (lf 1302559)) (lf 130306155323533) (lf 3260715) (lf 128653330415722)) (node (node (lf 102816082665643) (lf 1080983765390327898) (lf 102816082665643) (lf 102816082665643)) (lf 8120885321) (lf 3506547) (lf 7527172396562072010796))) (node (node (node (lf 581639) (lf 8633977048683239768122) (lf 581639) (lf 581639)) (node (lf 94905178124558541550665754) (lf 6494019617145101828134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131957033566408) (lf 125353386082388)) (node (node (lf 1220629) (lf 8265123235300205346880) (lf 1220629) (lf 1220629)) (lf 44535120453641) (lf 13651140117477859147826) (lf 981890282352754752)) (node (node (lf 1297071879269629968) (lf 8265123241897275113548) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 13893198023) (lf 3375425) (lf 105558888153128)) (node (node (lf 11068316686594672508940) (lf 792724801734443046) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 122060556427466) (lf 3506557) (lf 94566053756972))) (node (node (node (lf 1663115) (lf 102262635135034) (lf 1663115) (lf 1663115)) (node (lf 12953575583) (lf 7453376409769309945894) (lf 12953575583) (lf 12953575583)) (lf 1071986469458493610) (lf 123154362990688)) (node (node (lf 12416458901) (lf 8412634141893413404744) (lf 12416458901) (lf 12416458901)) (lf 1044945627757707400) (lf 16040845503) (lf 112160655720524)) (node (node (lf 11208532131) (lf 8053768276) (lf 11208532131) (lf 11208532131)) (lf 123709085556937) (lf 3473755) (lf 8053751848)) (node (node (lf 7449600047) (lf 1044916486537379848) (lf 7449600047) (lf 7449600047)) (lf 14832738461) (lf 123154362794024) (lf 1053936878858616876)))) (node (node (node (node (lf 1204357) (lf 119852807913526) (lf 1204357) (lf 1204357)) (node (lf 106114751766673) (lf 1044931879968833548) (lf 106114751766673) (lf 106114751766673)) (lf 123710025212065) (lf 102263910203450)) (node (node (lf 1302663) (lf 7527172407557188288576) (lf 1302663) (lf 1302663)) (node (lf 55530505183301) (lf 127556637884486) (lf 55530505183301) (lf 55530505183301)) (lf 132507192090831) (lf 94568469676076)) (node (node (lf 8043618172539944263818) (lf 8412697192288196706376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 44535388921925) (lf 3227927) (lf 131951865233494)) (node (node (lf 26940786663461) (lf 1080987063388209238) (lf 26940786663461) (lf 26940786663461)) (lf 6241820741) (lf 3457387) (lf 8043618180232095678508))) (node (node (node (lf 10000343173) (lf 7379562422871689527354) (lf 10000343173) (lf 10000343173)) (node (lf 12349374612) (lf 1044926383752790048) (lf 12349374612) (lf 12349374612)) (lf 130307497435301) (lf 981894679258415176)) (node (node (lf 14026940553) (lf 1008911876090396736) (lf 14026940553) (lf 14026940553)) (lf 98530627489893313900199942) (lf 132507057660081) (lf 864793393506025530)) (node (node (lf 4228112407) (lf 109959216676936) (lf 4228112407) (lf 4228112407)) (lf 8117504253868195217548) (lf 3522861) (lf 94563771711528)) (node (node (lf 102816082649251) (lf 1080987063925211232) (lf 102816082649251) (lf 102816082649251)) (lf 8120967241) (lf 3408249) (lf 8265042159511796252716))) (node (node (node (lf 1630343) (lf 8043699252721969889338) (lf 1630343) (lf 1630343)) (node (lf 12752216218) (lf 7453277330577507614758) (lf 12752216218) (lf 12752216218)) (lf 131957033566408) (lf 9329115220)) (node (node (lf 10537312403) (lf 1008911876493148224) (lf 10537312403) (lf 10537312403)) (lf 4899512329) (lf 25233924212) (lf 1080969474155085888)) (node (node (lf 15100813471) (lf 8855446073854818779212) (lf 15100813471) (lf 15100813471)) (lf 16040714439) (lf 3522881) (lf 109956800512040)) (node (node (lf 95119232770189) (lf 101166479269930) (lf 95119232770189) (lf 95119232770189)) (lf 1810525) (lf 10470088758) (lf 8634058105779951190060))) (node (node (node (lf 95118293082253) (lf 8265123232001670463546) (lf 95118293082253) (lf 95118293082253)) (node (lf 1441187619047702576) (lf 1044957170481479718) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906726117) (lf 131950724382822)) (node (node (lf 101165808402580) (lf 109956934828104) (lf 101165808402580) (lf 101165808402580)) (lf 50033081294923) (lf 3260675) (lf 112160655851596)) (node (node (lf 1351717) (lf 119854821228628) (lf 1351717) (lf 1351717)) (lf 123709085556881) (lf 3342687) (lf 119854821228584)) (node (node (lf 11745452199) (lf 1044925282630533128) (lf 11745452199) (lf 11745452199)) (lf 52232909938767) (lf 9329115176) (lf 102262634922038)))) (node (node (node (node (lf 1597575) (lf 8053751862) (lf 1597575) (lf 1597575)) (node (lf 864788446912544912) (lf 1044931880505704468) (lf 864788446912544912) (lf 864788446912544912)) (lf 1013431976714698912) (lf 1053944576715079738)) (node (node (lf 1695903) (lf 900825485436059712) (lf 1695903) (lf 1695903)) (node (lf 112713432342723) (lf 1044942878440718398) (lf 112713432342723) (lf 112713432342723)) (lf 16040943823) (lf 1053936881274535980)) (node (node (lf 121506572230805) (lf 981894677983346760) (lf 121506572230805) (lf 121506572230805)) (lf 12249052440094493458444) (lf 3277083) (lf 1080983767806247002)) (node (node (lf 1333091880732508196) (lf 128650914381910) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 5839052823) (lf 3441009) (lf 837764096744439852))) (node (node (node (lf 11074117765) (lf 8265006138411358617658) (lf 11074117765) (lf 11074117765)) (node (lf 1396146124410372118) (lf 828753601907441700) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1062977070777794724) (lf 112159246417996)) (node (node (lf 7674638256168252833928) (lf 1080969471202066496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 109964519030918) (lf 1085498367919390896) (lf 981886983817871418)) (node (node (lf 12819112095) (lf 112155958083660) (lf 12819112095) (lf 12819112095)) (lf 8707854109071898083468) (lf 3359035) (lf 8053506088)) (node (node (lf 8633859947400709554314) (lf 128650914381926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 104576584825608357357961290) (lf 3539321) (lf 8265060173910305767468))) (node (node (node (lf 900799099506311300) (lf 918836586618650682) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4094124077) (lf 909828290939273254) (lf 4094124077) (lf 4094124077)) (lf 13355992209000575549482) (lf 9329115222)) (node (node (lf 10256777031044682629126) (lf 1026926276210622528) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 114912455614601) (lf 1007677) (lf 109961632464968)) (node (node (lf 123708011454621) (lf 1053954471044661324) (lf 123708011454621) (lf 123708011454621)) (lf 53331750395977) (lf 3293511) (lf 1053952271081603112)) (node (node (lf 1062946280693907620) (lf 909823889604427824) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510321749) (lf 10470121556) (lf 8634085127377715462188))) (node (node (node (lf 7526974222789667537028) (lf 8855419042361449857082) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115624272048) (lf 1044931881982099498) (lf 106115624272048) (lf 106115624272048)) (lf 16175177933) (lf 94568469332008)) (node (node (lf 1269787) (lf 109958008569928) (lf 1269787) (lf 1269787)) (lf 120410282221763) (lf 3383707) (lf 10469687380)) (node (node (lf 11611185315) (lf 1080987063388209236) (lf 11611185315) (lf 11611185315)) (lf 132505178546321) (lf 3424613) (lf 125352379449384)) (node (node (lf 16040452263) (lf 7674593206973476683784) (lf 16040452263) (lf 16040452263)) (lf 15101321435) (lf 94566053412871) (lf 918844280247222326)))) (node (node (node (node (lf 1335443) (lf 8053768246) (lf 1335443) (lf 1335443)) (node (lf 1080969475564863632) (lf 828759098526138390) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 7181475939) (lf 105558753935371)) (node (node (lf 1140957193) (lf 918839882871832640) (lf 1140957193) (lf 1140957193)) (node (lf 125907571875973) (lf 1044949475913236548) (lf 125907571875973) (lf 125907571875973)) (lf 202317723713584) (lf 109961632350262)) (node (node (lf 990879889489084564) (lf 8855446071655795523656) (lf 990879889489084564) (lf 990879889489084564)) (lf 121509793849541) (lf 3457321) (lf 1053967667600113764)) (node (node (lf 58827831877675) (lf 1026940569861783642) (lf 58827831877675) (lf 58827831877675)) (lf 5839167561) (lf 3359091) (lf 8043645201829859950636))) (node (node (node (lf 13221798021) (lf 900822185827434554) (lf 13221798021) (lf 13221798021)) (node (lf 33539064422427) (lf 1044931881579446308) (lf 33539064422427) (lf 33539064422427)) (lf 1612349146651181126) (lf 9328836692)) (node (node (lf 10134659219) (lf 1026926274868330560) (lf 10134659219) (lf 10134659219)) (lf 44535120453701) (lf 1007715) (lf 900825489059938368)) (node (node (lf 14966579355) (lf 1080976068271833164) (lf 14966579355) (lf 14966579355)) (lf 6375989319) (lf 3522875) (lf 1008908577555300392)) (node (node (lf 24741897609229) (lf 127552476635144) (lf 24741897609229) (lf 24741897609229)) (lf 122610379350219) (lf 3391869) (lf 1053936877918912556))) (node (node (node (lf 614411) (lf 1026922976333430842) (lf 614411) (lf 614411)) (node (lf 35738356211743) (lf 7305793449980110340134) (lf 35738356211743) (lf 35738356211743)) (lf 130307900137643) (lf 1026943869403299936)) (node (node (lf 10134659209) (lf 918844280784126024) (lf 10134659209) (lf 10134659209)) (lf 128107132035209) (lf 1933532) (lf 109961632596040)) (node (node (lf 123708011454609) (lf 125351037157460) (lf 123708011454609) (lf 123708011454609)) (lf 132505178595533) (lf 3490133) (lf 5772050472)) (node (node (lf 3288719399) (lf 127555160989744) (lf 3288719399) (lf 3288719399)) (lf 14832853197) (lf 10470088824) (lf 1026915281094344748))) (node (node (node (lf 1187979) (lf 8634085135074296856634) (lf 1187979) (lf 1187979)) (node (lf 4765294659) (lf 1044949474168406058) (lf 4765294659) (lf 4765294659)) (lf 15906480301) (lf 128653330300968)) (node (node (lf 102814874558611) (lf 981894675970048072) (lf 102814874558611) (lf 102814874558611)) (lf 129206509461699) (lf 3195149) (lf 10469818452)) (node (node (lf 15369347237) (lf 1080992560946430036) (lf 15369347237) (lf 15369347237)) (lf 8855378520966094717072) (lf 3359079) (lf 837764092583657516)) (node (node (lf 35737416605737) (lf 1044942874816839688) (lf 35737416605737) (lf 35737416605737)) (lf 1008928926708908190) (lf 9060384822) (lf 1008916274136809526))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981896874993221686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751783085) (lf 1044926382410612748) (lf 106114751783085) (lf 106114751783085)) (lf 6510321697) (lf 9060679734)) (node (node (lf 1302667) (lf 102262635282490) (lf 1302667) (lf 1302667)) (node (lf 1613893) (lf 1044946176036126768) (lf 1613893) (lf 1613893)) (lf 62129856897071) (lf 864785696924631084)) (node (node (lf 120409073868947) (lf 1080973869248593992) (lf 120409073868947) (lf 120409073868947)) (lf 8634058124478226456714) (lf 3260687) (lf 125354795368534)) (node (node (lf 11208507526) (lf 1026943867054456918) (lf 11208507526) (lf 11208507526)) (lf 6107603027) (lf 3359083) (lf 94566053494828))) (node (node (node (lf 4630585349) (lf 8053899318) (lf 4630585349) (lf 4630585349)) (node (lf 1507492) (lf 1044942876024799258) (lf 1507492) (lf 1507492)) (lf 1603345245796859940) (lf 109960223178824)) (node (node (lf 11879456909) (lf 918839885153534016) (lf 11879456909) (lf 11879456909)) (node (lf 1026932878649892996) (lf 1044949476315889738) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 132507191877809) (lf 125354795368502)) (node (node (lf 2214846487) (lf 1026930674257133640) (lf 2214846487) (lf 2214846487)) (lf 121509793800333) (lf 3375405) (lf 131951865299056)) (node (node (lf 102815948431523) (lf 1026943868396666976) (lf 102815948431523) (lf 102815948431523)) (lf 6510256201) (lf 3539315) (lf 900814489111822380))) (node (node (node (lf 1122439) (lf 8855337977568157040698) (lf 1122439) (lf 1122439)) (node (lf 94905178115550791936065562) (lf 828755801064947750) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16108036324) (lf 9060532308)) (node (node (lf 151734014066692) (lf 8412697187890150195264) (lf 151734014066692) (lf 151734014066692)) (lf 4899528713) (lf 991349) (lf 1026926278626541632)) (node (node (lf 1297089471455674384) (lf 8634058123372137234508) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 14966972619) (lf 3408193) (lf 981890277923356712)) (node (node (lf 11068316686594672459788) (lf 792724802137096230) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 122060556427418) (lf 3539325) (lf 8265123224305089069100))) (node (node (node (lf 1155085) (lf 1008908577555529786) (lf 1155085) (lf 1155085)) (node (lf 12819325103) (lf 7674737338654227218470) (lf 12819325103) (lf 12819325103)) (lf 129758144315562) (lf 123154631426144)) (node (node (lf 12416360585) (lf 8633995070778330677320) (lf 12416360585) (lf 12416360585)) (lf 1044949476249747592) (lf 15973728446) (lf 981896879422521420)) (node (node (lf 11476967587) (lf 1008926169741606996) (lf 11476967587) (lf 11476967587)) (lf 132505178579145) (lf 3490139) (lf 123151745466408)) (node (node (lf 11879702699) (lf 6493929528659879837704) (lf 11879702699) (lf 11879702699)) (lf 1008927827197264028) (lf 9328967720) (lf 1080958476622889004)))) (node (node (node (node (lf 1335429) (lf 123151745450038) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 127555697999884) (lf 132504104607917) (lf 132504104607917)) (lf 123709890896033) (lf 1008908580172857402)) (node (node (lf 1433735) (lf 900825484228100160) (lf 1433735) (lf 1433735)) (node (lf 55531042054213) (lf 127556906319946) (lf 55531042054213) (lf 55531042054213)) (lf 132507192090799) (lf 981879287236476972)) (node (node (lf 8043618172539877081226) (lf 981894676775387208) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 44535388921869) (lf 3277079) (lf 10469965910)) (node (node (lf 22542605918217) (lf 123153356161110) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726246480931749908) (lf 3285391) (lf 8264979109117012951084))) (node (node (node (lf 11074084997) (lf 7527136375461634375738) (lf 11074084997) (lf 11074084997)) (node (lf 34638307680279) (lf 1044931881311010848) (lf 34638307680279) (lf 34638307680279)) (lf 129757943210180) (lf 1008916276754251848)) (node (node (lf 11879587985) (lf 1026926274868314176) (lf 11879587985) (lf 11879587985)) (lf 98531217785703672605851654) (lf 132506789224625) (lf 900822190525055034)) (node (node (lf 6375596055) (lf 8855491107652069310536) (lf 6375596055) (lf 6375596055)) (lf 8707800064226900869260) (lf 3359031) (lf 1053936877918584872)) (node (node (lf 129205167055019) (lf 125352379465828) (lf 129205167055019) (lf 129205167055019)) (lf 1794139) (lf 3424633) (lf 8633977040986658373676))) (node (node (node (lf 1122313) (lf 8265060181606887161914) (lf 1122313) (lf 1122313)) (node (lf 104466155389082) (lf 1044931881713664038) (lf 104466155389082) (lf 104466155389082)) (lf 1925227) (lf 123154362794070)) (node (node (lf 1286293) (lf 8634085138372831739968) (lf 1286293) (lf 1286293)) (lf 5436416009) (lf 1007723) (lf 105563586232384)) (node (node (lf 10805813393) (lf 1008918474770874444) (lf 10805813393) (lf 10805813393)) (lf 16040845519) (lf 3547567) (lf 981894675969933352)) (node (node (lf 130303739125925) (lf 909820591069544490) (lf 130303739125925) (lf 130303739125925)) (lf 6510321755) (lf 102265051504698) (lf 8855419034664868462636))) (node (node (node (lf 112710479093893) (lf 8412697184591615311930) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187619047702560) (lf 1071984265803972646) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15906726093) (lf 9329115238)) (node (node (lf 101165137297544) (lf 981894675970031688) (lf 101165137297544) (lf 101165137297544)) (lf 50032947060803) (lf 3449251) (lf 1053954473460580428)) (node (node (lf 55528088969251) (lf 1026943867054456916) (lf 55528088969251) (lf 55528088969251)) (lf 132505178579089) (lf 3514795) (lf 1053965465221333032)) (node (node (lf 12819226795) (lf 6494001586253917896712) (lf 12819226795) (lf 12819226795)) (lf 105784551419033653416149022) (lf 837764098019508268) (lf 918839882200645686)))) (node (node (node (node (lf 1204363) (lf 123151745466422) (lf 1204363) (lf 1204363)) (node (lf 1080969475564880044) (lf 1044942875622146068) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 123709957996704) (lf 1080966174479351866)) (node (node (lf 1695919) (lf 8633977051981774651456) (lf 1695919) (lf 1695919)) (node (lf 125907571876035) (lf 7453376426261984362564) (lf 125907571876035) (lf 125907571876035)) (lf 16040943791) (lf 1080958479038808108)) (node (node (lf 121506572230797) (lf 8412724213885960978504) (lf 121506572230797) (lf 121506572230797)) (lf 12249052438445024641036) (lf 3178785) (lf 119857237393498)) (node (node (lf 1333088032240467976) (lf 131949449314390) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 47834326425623) (lf 3457393) (lf 7379562415175108132908))) (node (node (node (lf 13221601413) (lf 864793391090106426) (lf 13221601413) (lf 13221601413)) (node (lf 1581241) (lf 7231871364596804927524) (lf 1581241) (lf 1581241)) (lf 61029808365639) (lf 1008918475777507404)) (node (node (lf 1543675923) (lf 105561170018368) (lf 1543675923) (lf 1543675923)) (lf 113263121064070) (lf 1085497268139327664) (lf 1053944577855930426)) (node (node (lf 14966595743) (lf 981896874993287244) (lf 14966595743) (lf 14966595743)) (lf 5436465223) (lf 3391803) (lf 900822184887795752)) (node (node (lf 8633913990596238000266) (lf 131949449314406) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 104576584825608357357961242) (lf 3187075) (lf 918828890037256236))) (node (node (node (lf 106507) (lf 102260353433658) (lf 106507) (lf 106507)) (node (lf 4362575917) (lf 936849888703545382) (lf 4362575917) (lf 4362575917)) (lf 13355992209000575352874) (lf 1008926172358901850)) (node (node (lf 84023517546408279781031942) (lf 105561170165824) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 128106595147913) (lf 761917) (lf 981894680399265864)) (node (node (lf 12953329809) (lf 1080976068808933452) (lf 12953329809) (lf 12953329809)) (lf 62128917192781) (lf 3457357) (lf 109959216431144)) (node (node (lf 1062946280693907596) (lf 936845487368699952) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6510321741) (lf 10470088790) (lf 8855446056262632734764))) (node (node (node (lf 7527046280383705464964) (lf 981886981401952314) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115624272032) (lf 936849888971980842) (lf 106115624272032) (lf 106115624272032)) (lf 16175177901) (lf 10469670952)) (node (node (lf 85232590957989897410068490) (lf 1053952271081701448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 129206375243971) (lf 3211529) (lf 119857237147732)) (node (node (lf 125905692565667) (lf 123153356161108) (lf 125905692565667) (lf 125905692565667)) (lf 132506252353681) (lf 3457381) (lf 8053899304)) (node (node (lf 8781505959783715651750) (lf 1044926382142177288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101321423) (lf 94567060668460) (lf 109956800512054)))) (node (node (node (node (lf 1597587) (lf 1080983764853276726) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 1044931880639922198) (lf 3959873587) (lf 3959873587)) (lf 7181492323) (lf 105562176667712)) (node (node (lf 2214731789) (lf 8043699256020504772672) (lf 2214731789) (lf 2214731789)) (node (lf 1026932878649893058) (lf 1044957172494745668) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1657386792661942320) (lf 112160655638582)) (node (node (lf 990879889489084556) (lf 1008916275747618888) (lf 990879889489084556) (lf 990879889489084556)) (lf 121509793849485) (lf 3522857) (lf 125354795532388)) (node (node (lf 90067113590792198824411146) (lf 1080983764853375066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120885333) (lf 3391859) (lf 8265006130714777223212))) (node (node (node (lf 1105927) (lf 8043681238323460374586) (lf 1105927) (lf 1105927)) (node (lf 34638576050203) (lf 882806693040783396) (lf 34638576050203) (lf 34638576050203)) (lf 1612349146651181094) (lf 119855827861588)) (node (node (lf 10403094675) (lf 1053947873035206720) (lf 10403094675) (lf 10403094675)) (lf 4899528773) (lf 1007667) (lf 918839887569453120)) (node (node (lf 12819095703) (lf 112158239785036) (lf 12819095703) (lf 12819095703)) (lf 14027448523) (lf 3277119) (lf 1053944574500093992)) (node (node (lf 33538124898317) (lf 792710508083281932) (lf 33538124898317) (lf 33538124898317)) (lf 122610379350171) (lf 3416479) (lf 1080958476085788716))) (node (node (node (lf 1155211) (lf 102261427175482) (lf 1155211) (lf 1155211)) (node (lf 11732412989545260630046) (lf 7453367402570055188518) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407411765419) (lf 123154362843232)) (node (node (lf 12416458903) (lf 918844280918343752) (lf 12416458903) (lf 12416458903)) (lf 1044949476249747652) (lf 1958111) (lf 1080973872201597000)) (node (node (lf 8265006124671624773776) (lf 6845808724) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 123709085573321) (lf 3359067) (lf 123151745450024)) (node (node (lf 3154468903) (lf 127556637384774) (lf 3154468903) (lf 3154468903)) (lf 14832853149) (lf 10470121592) (lf 1080958476085936172))) (node (node (node (lf 1187975) (lf 8855446063959214129210) (lf 1187975) (lf 1187975)) (node (lf 13356277955) (lf 855785096081817648) (lf 13356277955) (lf 13356277955)) (lf 8855504637150434525356) (lf 131951865233448)) (node (node (lf 120407060603027) (lf 1008916274136924232) (lf 120407060603027) (lf 120407060603027)) (lf 129207314800843) (lf 3244301) (lf 128653330301012)) (node (node (lf 15369281669) (lf 128650914381908) (lf 15369281669) (lf 15369281669)) (lf 8855446076609906966672) (lf 3408231) (lf 864785690750533676)) (node (node (lf 62125695672361) (lf 1044943974328483848) (lf 62125695672361) (lf 62125695672361)) (lf 1843297) (lf 123154362794038) (lf 1026930672914726966))))))
set_option maxRecDepth 524288 in
private def p18237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87609d824903de09aa10bc21d0106085a5a5c3e500e2048a5a4c41b08452d1e23584dc854f15bc2c5429f853e00441534b458a562d0e16d84a0968302a403b4b3f85020a8259ec17d04552cee221842e967314ac2c38454966f06ac1284b3587ba0be41e24b3387be04041e34b3187b61372284c3e10b4908261048508965f050c2094af987a22be2596c493013115262a4826e894b129426e41c584020712595c35308212ca60d584628aaf155c2b24b27841e12d2592c1f11647059c0da4b2180ba016c58a4b1f89c6093258ac41d08a92be61c383ba87970f741e54ae1887e160c2864037806e01d256ec30706160a045744abb87c6048a558c02b00e92abe23e833289fb0efc20583fc80d701ac27e81468b9302fc09981110211171e2368466821b0f14086453f816614fa2e2c34b0345170e23784668b8311bc56845bf891611922dec4ad09b916ee23a84dc8b7311d45684519817a036a27ec4fd0a31001e2878006895312a426e45b783a613722d8c27f034516a61a081a28b4f0dc425b42d186ce12da151c27f05a20a8a2d2c46f09b9168623c8ad08b3b157c1da44f989e6131222cc4d90a9a09ba098c5590b45035e09880d680af015c27c4051815e2b82020c04100a11156267845888a7133c22a4425899e114a1dcc4d107710ed626883b4855f13242124045808a0aba035c05700d50ab602282ac81ab010c06a459986ae2ac21c7c4cb071d133626384cc8487134c12143bb89a20eea1dbc4d1076d16462688aba848f134c123424589a609122c6c257155d109e26484268843132421044238992108a2c0c5b10b4115d62d885808adf16c42ba454f8b7e1672294c5bf0a5113ae2d484ea8a0316dc280454d8a9e153229ec54f0a7914b62a7852c8a3f153c28f45678ade159a2aec56f0ab915662b785588b0f16642c645838b32160a2abc5990aad15de2cc857689db1724276457d8b92161a2b6c5c90af9150e2a1856c8ad715ac2c844e98b7213a226cc5c709b1168e2e284d88b3b16f426c45418b761362295c5c309b114562e084d8898b169c26245118b4a1312286c5a3098913b62ce84c4800f13b400344eb89d6001a274c4e9000d141e2688b1487db018c57c430380ca0c0a03cc05f00f101de02f8076830b012c0c2430580ca0c12184c0650611061e02581868313012c0c441b380c606ca0dac063036905a60318168836f018c0db40db8092036a03ac05f00e901ce02f807280ab011c02a410b80c2042a084c06102110ad602682b4856f013415b42b385060aca15cc02f15b9097e056850c8317012c0c541f7892e07da07bc5990a55016602c80f681af0ae406b85110a82097a15cc3ed0a0e097a0d1c04d057103de07b851503452c7623881d68a4b122c27345158a4a14522a0c56b0a812c6e00f82a48b1f011c01780548a17163c285459b8b36153c2a682709633018c0f38098860f019418345098422026203dc07b0a120352185c06506151406280807a8a0f141c03d459f8b7e167c262453f895e086a283c5070b1e14fa58bc1eb096113fe14b8ad489f3010404e806b00a213e427f4b15879e0e241f583b6833f016c0cf4b13832a14742d94b1184ae07f413845378b7e14da292c58f0a492c3e05381d104292b9602f80a703a22b922a4c5af0a912c360b6822a8ac3133426c85ad0b7e16f228ec5990a3915162df85608a6b14d42e485448b5f16c42d74b0b819e08a227ac26d09ea14d2584c15504f1046605281188b2f00740068181045514861c38aca8a07020404385968343068403d85030a4113e62d484f8960f172429a44fd8b7213f2565c4c509b22b2c2ce4b05898a2c142b84ae5806a01ca282c50500f515462d485508a1b00bc57245098a1a16a4282411980be04642cb45038b72140a086c061021905160408214818f051406385190b721422582c5c90b3916262df8588821f0184060810e8b2f00cc03941f3809607cc0b2818489e3127416dc4f10b2d00c601882da8a67018408744f389e614ca2a2c54504dd2c0e06780ea89df16bc277854904d92c06058815e89eb13d42a24aff82ce00d40c04afd8a8a14be2e4852e95f70f7426e45a18b4213122afc5c90abd084e05782148417084c105809895f307bc0d9438388de0f7417c832a86f30de4042838295ef003400f82a095eb09341288af380c6059c0f781b495e309841264adb85062b6a577c065068a0a0c185450f8b1e143a576c4c9084e2bae26c85750b621702159c04d068a0aca574c3e106692b9e03f808d02bd2b9602382dd00a92b8e23e84dc95c3086c56fc09302bd2b7602380ab00a92b6e03283450605103e20784dc95b3102c26e431980ca0a0418c42db808e02b416d805486330c6419f830295af136413685bd0b7e151a56ac17f02f2008a569c47d15a30f9426e4acf87a613441788acd876a13642af8acb8b9216ea0b4c1690365115e26882f108ad2b2626384cd08462b1e2d685738b7e15ca562c4d107a62b0e0e184d90a5616642e14ac188fa2afe1f084dc957b13441e982f107752aee1e783b6931b0d7c1b9809892eb2aec4ba839f13192aee1d183a912c51efe45a82570f7d2ae636682570d2d2ade10084a0956b134c10f825b04a6090a0c5c16903da062a559c3cf09a20fac1c483b495630f5c1894aaf8402070a556c1830329) (ReplayFast.packedGroup 6 0x2ce2517c3a70752249a30ac9cd09cd180e1d383a9073624220afc13302bd1006267841d167101ae04f806a848f095412343398672100227ec13d09f9154e1a9860285a311c430a42c7858e154a0c2c3dd030904d60f4813480af11d41684025804a015a334c03d0cd117be1f285ee897f11b423041ed805612fa0b4c1ed02d1287626083ba869f0d3c507c1f1013128260aa81be940b05c45a449f98ae6146a0b2c165030d27de23684308a33146407949cd869207c422f84988d631ac412986c09387094c36146e787a21b9a4e0c29116bd1b9e1ec86e68c070b1430146738156086a338c25103922bd2337c97b0522254a336c087093919ae0518ab08cd30724215865b82ce060231cc46f05ee118230cc3e30a09185e30b88ad073e234a30bc39b074622da30ac1ab03a90d5620d83550999184e3088641074618ea308c3a9073e193a306c3e50245182e23c8abe86470c8c25446098092011c07746058402095c138460395320b2c55243ef87de150c2894601833a2ad22a8c5510c760eac3294553859a2a622a8c3a5073a192a287c9ff057e27f2282c47709b900062a985510a1e141400080d48bcf179c4fb45fb883610822fcc2f908c117be23e8071066913a627480408bd717ac2f145ed81e203bc0678ae68bd7191c0c185fc8bd317fc32f81830bc9179e0c689f88bc30f7c080811c8b3316644f445df839208522e7c3df09b916a60c78a008b3328bc0c88a2c8a770a0418144bf81460152253c15d06da1052058c0b10825115e2c3856486ab16b42b98420861b0b942d482e883bf107421041bf87c610520c2c2f90665058e218842f007a2cfa098c3d702621662095c483083e109208fc47d00e2075a05cc297053a008a045c00d1635016612b817103fa071a00dc00b16fe006c5bc84468037022400c818500162dfc11b801b0c0a17ac02c866c8037002c5bf823700ca018c00d80b90bce022c04485e90932120c549401b80162dfc11b808b01120194031801b14f22a3c08f84990cd61144549411f80ca018c05cc47108cd006e0448019030a002c5bf82370116016400d80b90931006e0448019030a016400d8a928173006c032805f00c6171c238860103ae07640fc816d093a2d24043c56f0b29006e03280630902120c00d860280b3060c52c401b88e21192005c01b0c32002c11b85fb010e0c3412c84cd023e131c03180610b5a16ac29781bf0a9e134425f84cf139a27044e1823303be058c09580b900b106fe30b85ef011201f402f80630bc208640ff8a0b037e29c2186c01b0016185c11b85fb0bde021c044807d00320d542f0411f861a047c308435583fe061410c8a1d149208c453f400b846e006c30c84c70bde002c1aa8611099a0c342d684570a9e017c0318a79037e283a22bc4cf0b7e18521aac01b023f047c2e7430d87aa1832005c237003617ec0448019030a178400581830c25002e2f7806500be002c0318019148e281452a81bb037a292451a84ab095e0604215832f14ae294c186860a83831144528415182b609da00dc01b023e05442ef401b82a217e412a86670c12087c269864d09960f5400d81c106aa19c433783cb883e2b2a1aac06500c6170a0e0c06500c20e1c1e5865a8037054411b808b00fa0d54339837f0036110c2f6401b82a217e43048673011601f41bf85bf0ce2067431c86670c9a0f542658255043e134c11b801b0382115c0fc8ac288af12cc23982750cd20964148841d04860abc2b785388383067412a82370902129c2ef827504b213941218b990a76196c2c384568037054400d85bf0ce1006e0a886390c9a17e411b805f0036002c031819d147e11cc2568669054a0a4453981c1141128fe0b684310bd919ce11b81510bf20d54333806500c629dc33985ed0b8e110c5c786708bdb17b431c864d0bf2006c00580190cd20a940c0829102e228fa53bc6390c9a019400d800b00c60d5c53b86710b8e19a41528291151529de0ce8a7686ab18e43268667011601f400d800b06aa18ca5cdc41b09922b2a5ccc06500c20f7c1e4435586f60a841aa828b151518260a886088bab056c13d415182a217522ecc365083117562ea839f0bb12e5e24084e68b7f11ac2df4b95852210825c9c47309b90cc61f2833082a3017c030815097230ff42734b8f833a29e25bcc05f00c611ec5bc4b7f80be018c1078b7e823f017c030811e97170f6c5c54b8d898e15825c5c06500c20fd41e44b898b5e133208fc3e302aa047a5c3c2f107692e1620e819d05e211525c1c52b05b6126a5c0c47109b92dfe23b81d6848f0674123845316fb161c29d44f189e214aa5bdc52b0aee10825bcc17d03b12d5e5ab84cc96ef131c26982550ac12dd62d684cc96d7134c12a8b6a893f14ac16d849e8b7f019403185be96e710742114b7189a62daa5b7c5370a6105460a88b6e810f005c04380da96df033c08d4b6d8ae6153c25e842296d706742a08b0704852da6059837e84e702bc1398214880310041f84135815e04d404c4137815e04dc04c4b67869a0ada5b2c16703652d8e20e8ac8958f2b1c2664b6184ae09ba5afc41d055d2d765a9809916b701841284b5984ae080456b4b57893a0b6c2d94b5583d208525a9c06303de02625a8c46f08c513de1ef812089d313a427b407b808601ea5a7c1390182036a5a6c34b056d)) (q (ReplayFast.packedGroup 6 0xe9e0fe8ac4862b13ac49b83a7062a18fc5d88c0c862b0c543e085f1075a2ec43d34315899e2e4c1508115045605b418a893f11361d64263825703fa136456b852d0773096460a81c2862b0a8407a81bb116e186c5d888fe83770bc426782570972066c12582590376131c25d8765157a07f42b441bb84ae153c2a085a315ae151c2af855903762d841dc840506290e9e2b284eb0033006422183a70cb30ea448a4019874e0ea448a86590031159626784eb17260a8408a822b02da24dc2b287b50a360ea43db47b58752229a28dc4cb04ae153c28d83a90eb6254c40485f783fa2ab22b2c4eb054203d449b856509d61ed42218019075217da3dac3a707521ec22b2c4cf099629242b385a3074e095c2b2844300320ea4311456587522262150c4730542110c5fb44eb961615945fc84eb126e1ed43ea87d7119d1ed62b28bf909d624dc3da87bb0fae22b23dac56517f213ac49b87b50f8e1f5c46247b58aca2fe427589370fa61ed445087d784ae2e323e9c2f1126e13ac2b28bf90fae25343e9897d951e04aa4a6cbf9098e2cec60388d1873e22ea3ebc4c7129a1f5c46882570a82157c52480f50f7f2bd44ad4565961615923d9c09703e22e422b2c4eb098e24dc2b287bf07522fd43de893b0f6622ca3dfc3a912f91ece1008357181515963df84cf09d6131c49b856515661ecc44d82570a9e151c2c987591622102455b4ab386ae2acc3cd872b040a25aa559c357182625ae2508b890b291efe27587bf075225aa3dfc4cf09d6131c49b8565127a1efc17885410abe2acc4b1495b819e08aa2b2c3a909d713ac5a18af101ea26b44d5899b129e256c17885650b0e04ac4d44b4389d625265fc8937135a1f644bb88d30996080412b854f0a82151c2af895b01ea2e8412644eb89d6268c58584cf09d624dc4a487d112da269446483570996303a275c93709d62c2c268897f0fca255446c84cb17b6095c067822b02da2b1656b8c17158913ae5858b430f822d0c27584d1126e22dc49f820104ae033c178822b15ea03d425c819b049609641368ad70a8e12ec2a28abc982708040ff8742968713ac60987a30f6e0d5c067822b0e622bd41028b429827132c27584d1126e304c453820104ae033c26c822b0a5a05b456b858d182f096460ac19b0495304e1ab8c13019e08ac3a58af503fe2d0e07a8a4916861592609c35709961344607c201181513ae4c084eb07d6265a24fc20104ae127a3a3c20103fe1d1a603c2570a822b5c2af8259181e29225d8c44300312c2e11b8b0a89ff2ec426c44eb870e132c46d87e7180e255a00cc01908e613ac291843101fa13fa608c33f060d303e07a824c981b25b41d688ee9817095c5a244f1840213c2604c55f076d301e12b8ace980b034c601c17f04553006178812a97a3080424e4b3b840207fc3a442a184a209340f782a0928b03d45e8452388e62cea275c44308e62fda0cfc49106c212c20b0c16109d6148c0cf4937928a24da5ffc20104e12ff607a811a97f70e1c2c8495b929e256c4cd8abd1355029608e8121014a01da524c38715790a8652481b5001e00841504bf989a2133c4cc493797f20f5c1e7893697f324e41e9896697ef2bd42184bf589a2133c4b44bf383fe2d125f8c1ff03852fbe41183a710052fae1ea83d1133523fe47f88ac94ab07f4136495b93360e1c4bb48ff875a223a301c80f07561ff21d0c8ff0c0629541d048ff92b623fc5f54bed879e25b24adc95b12ee0e9447848ff873e0eac47f401980c200645e24beb923e0e744c743a192ca0e8447d4be9883e120c229424f80c2018c1274be78fa2141c3e24be593460fac4ca4be3829e048c05180ea97c3025c042821897bf098413b4bdd957a141c4a14bdb937208043f24bd989a2133c4d14bd783ce06d25eac2f112a52f4e07a83ba97a3050c08e4bcf8a8e09c25e6c281061129fe53f8bb697970e8c1d6890497932f241e983cf129d2f264cd83d712912f1e38d83cf0e2d2f16128824d03de06d25e1c6f307ae1c6a524ca4903692f061c487b8964f11dc5934bbf8dee0f3c37c44ef89de1332563cac703bd15ae1c289848aab15ac2aa4bad975a0c1a529c3d107aa26622b4ca530ad11c461e883d50e212ee619f8bb8977b05c45644bbb8752242a4a2c3d107b20f544a24bb986d60c1a5dbc26104952ed61c284ec9767106c5644b17962e12da5d8c54d16212ebe1b5841493830dac25844018992158218bc03500f106f614884cb0b46145420085590ade0c5c0de89c0930f0e7c1d48986975b025c0428215173d2eae219843108860a82374c6e90dc60f5c37c46e987b20f543744ba9806a01d25d3c1f903a92e9619f8410974706341364ba184b209b25cfc33f069212d25cec107078d2e661488354971f0e6c4c84b7f85060d141824705873e1c125bdc39f13152cfe128824b0276042a59cc4cf16371074573caeb08452ac62c5856f03bd2a4e0568054951f2e242c54a8b86d2026251ac149013128762cf8b748973287425c84bb08aa115c1dd4a1d8a8228d42af8a1c818304e4060810a94ff098430a4a798216093253bc41b16f529ce2c48593093529c620f8a3494af02cc10d4a5587460eb44764a538a9a09b228cc51901e129462c0858b08a929260b38432948f0d942084a3f853610ca171c36708860a6c1714a35899e) (ReplayFast.packedGroup 6 0x16cc2d585830a5e17fc2f48a6f090619841178233043e183c1308af11722296c27383c3097e111a117c663090619842ff8091011a09645c884e70c9e08bc23884dd077a1182117c663011e01fc026804b009208642f981ff1496286c4e38437072e08bc2cf4a6f8bd217fc32f8091011a012c537843f088e130c20f82330cc2096425f846d1722139c1de84dc965311c4594421b8bd2198c03f808f0436012c3108205009a292c0248a1b072a193a56ec04d00962a24542843b149d2a3e14382e08c27184c325839b0cc913f6183847517722b721a1c34309f91c460388a8e8bb30f842ec43cb8e222efa0c2c46f030905de23d8176865f133c1e540d78086035a000c04300010cb619784db065908362648b6c840f0834103809897630f4c28a481b87b6206a409c813105115262a484cc965b12445964bab84ca098c04c481b87ea1052409c813073e206a558c1eb0431028e0518076875b0eb4558417782ee10c25d0c02301fa09325c7c48f03d612d20e1c19d0385294e529839f07562242188c31108492e265c4897707ae24fa5c4c3d507b2253a3fec4730ff90a06032828082830504126408981fa0334090407d80fa022410a4b63812e2d8a0f5c1e703d6118a150c1e70365020604082a0828b024c0a24b63810a08525a1c167036d25764c2895d13290a06140802296770c2414084328ffb003c0108baa8c0702dc06a43ad8c060eb43fe4a5584ae295259cc36b16812bae1ea8b6a958b0c0425f456b8a0e15ac4b64abd973e0c1a3fec7f70ffa0ea440141498afa114a07dc0fb029204724fdc9fb1502064452c4ab382fa076a198c07106612ac65f78814955f054c20b4a3590ee2ad4410414f829e28d2547c3e5155d0d2e1a582e695172a2c1d5839f12092a2e47b83a512c1294e44783a5115125664ac83ab073e23f24acc959074a23ba4a4c38707a22522524cb4f01d527e600c83e309ba27e420c8325019e048a4fcc153003126660cd899891ff23fc55e499985d611524c5c27f0569260e1b1837716b9259e20e842492bb0bc44a1494d82a61062403c3d107b2201a4a3c3d107b2251a45cc387070a22e23ebc2910fad252660485409283006449cc3e309b910f62bf843c926b2c145a448c584d203e412647d7851e23aa2c8c2910b21185e5a488d68b230a3c4704569870e2f02283c387071225921b6c36d06b60262260c41d177912e61d183a90f7106ee5da8570803300640dd84b9098225bc00c8986898312e400c81bb075212ee1d1895c897306ec00c897900322e3c4d34423918a16320e3c20109dd06f655888d083772c2c25c81bb038e108c2dc8937098212ec2b4839f13161f0c0de8940898326ac4cd87d911a606f44a74423838e12e40dd8bf9084612ec067822b02da13045b18a5289830e7c3eb87c28977185c45d4423838e12e40dd8bf909921f644a488d3135a2fac12b854f0a56151c07b8bff0286033c3b8860d00ce01620e3c1bb12ee25cc20e87bb177a1d7a0ddc4b9038e16e449b81bb08460ea425d839b128626543e281bd84ae06f225dc39b1309108e1d483158c2e230a0ddc4b9038e16e449b80cf04562bd407a8315084612ec1d189610f7206ec49a44bb87462562211c96d0f8225fc0dd893e862b22dc1d188a8838f12e40e38937019e08ac0b68af501ea0c5421183a917b212ec260838717ba2f945fd44238752108a0e3c4b907ca0c54067822b02da2bd407a83a907aa2f6421184bb09822f9c5fd8af90a0e2f940e38996898313242b185670ade168c12b8b730fc912ee26489a309761f42211c8c91186108c46c43158972033c115816d15ea03d407c84c104b2092c0b3831489832fd4264893916ea15cc2a28ac916e613044b4896107d6164249cc96d0f8222dc4c083cf16b123fe28d8b5e91d30a4414788e88aaf155c189459d8b3a15c20dec4cf037919b6102866d16e501be037860c8f8f106c2cf41bd85e206f224fc2050939071e175820104ae132426c852d038e019c2c6852b0aee2d7c22882870f8e127a468c41d08a523164628b72919f133c57581de918b14b42bd47cd89a2133c3e6459b8b3612821d3c257074d1f4e4fc8198874f080455b83a704d9021e04384a08f8f0d4c19647bf840a1f8a3dac41f09061eb60c1843e8eb3060c4e2463f868e0ff21acc3591515115e22b84248ab70e3c2ad857703bd108e20e84230a0e146e2af857089d7132459c44bb84ae2ce200cc019097304043df40198b4200621d3c2db0a950a8604a837a803313ac5c98937054203e408a822b02da05e425d801917f212e44cc89730faa252c467876f0996095c1d344b989d60a8407c8b93022a08ac0bc84bb00322fe407a89370a361eec4b38939115a1d7c178825703fa25dc25c84c703362b5c12c824a8a3713ac15080f9172604541158179097600645fc89370a36266c2b4c39f1305146e15080f50a3617cc3ec83ab17621eb228dc51b129e15961cf89408a37132c52485670b46095c46888d28977098412583158f6606d200cc4eb17260a8408a822b02da24dc18a801917ea25a445987bd12761d8412b81fd12fe131c562401989d6006418a84bb07521f9225dc93709d60c542688b9305420454115816d0976146c45244bb862a12ec1d488d88977134426584eb17260a8408a822b02da24dc1d482570ef2))) (q (q (ReplayFast.packedGroup 6 0x402253c3e1094d121e08885f8827311b4217410f8272043a01bc0a9006d0fbe13187b2878711ac5c740fb87be03ea1c0c3ef0c050d362308467069a283a09ec3c3027907460e8838088330f8420c4427961a109a0fdc1fb090e1272036c05300da02d22d8c2e90b620b9a0aac3e302a9296e1298b8c94970f845d7437d81620df42084a4381320fec24a8a41878a136c230493d8992132c47941a18536148a02dc05b034105ae0d8816a91d30d4c40d46ad89721f041cd87c48943155c2504409968a153c2048bce8d0f11b4219459f89a6087c2cf46858b2a15d43d644c591d223e4146893c8707106c26241858bbe11e4219818502ce00d40e68382886b0a6c21a4335866a1a1c1298684866b095c12a86ac86170cd41ee830b065928e611b8226945b110c2184a2b8156000c50dc2370451284e56d82e1140f0cfc1814a03833a2fa22adc2910ab5108602b84210f5921ce0be8872817f02fc08545f9817e04cc08541f188de17e200ec021036606dc0f88638801b0074006818093db11c40d581d893d30d5c24d45a981461372202c475157d063e0c78a2b14861014520418f8b5227a40c78a2d080a29b24f4c9e9080a280a2d4c5a914d5273606989cc93cb13341028b1293c712f456440ef807200bc07749cd82f608aa31fc159082d155e3f387d906ae1eda09ec13d0c7d127e1e982f10aae127a4a4c46b08c1232e241849a90e711ec219411b81fa09440e6811a819b003406680a48bbf0be42e1438380e6020c054838303690cce5f58bed12ed0cae1958333015201ca1cac4d109962522198c47d06610526241841f02910e06053803500ee2b445724337865a11f457783dd06690ab61d183a9115100161be82ad15c5000e0f385de80030cdc09382c3072a0004001800480030b0c093839500010ab61be83e10701011621d804480030004156445384a6114a357c34d034504fe09f80da8693011c0558098860f07c41a4845f139a0c141838021078214140da4665899e1992337c8cb075222ba332c4d109a621ca331c66f135d198601e82a481b30364061407b820a0932002c07b00020014156413b84a204ec125465f829a105a328c14d082510de506843713c5190e50a89e50322284a247c46b03d6123c259463d84a61aba27bc2c5057a27f2030c253043e096c5b8405f80be018427b445788ae0e7c1d4865088af18f41d18642876b0bc422b83b48a4f06745384149838606740a485268cbb2c1c55a465780c62d6a327c4790861190623c842e8c6f1c0c1ea871a8c5f008c083824c80cb018c03285c685a306ac168862183b2183e05380748bff089c11480390bcd161614881de884313cc2c2415582aa104a190cb05084100de19080368be7054c20945e982b210622f3c1ab036206022f2c25304b62ad4136819b174d176e12d84d304a62b5a2e5c19d084516761308274838709540e1453b806601e227ac25704d9050609e814080af060c02b41938326179c4f64193832606440c78a3c832728e40c98a4e81470f6c1f1810a805700ac05144e9806a2d02261c3d1070e1074148842105e2167224fc389170d10d623c8434891b060c21c434186820ada229cab504b613d2058c0b1082110fe5348aa308762aa221bc191140d0d161a3853a848b087c1224283868a0a0c0d140d588da118a021c47703a9001e11a80d50086001a1f9c3db07ea0f1a0fac1f5031108ce1f98ba5078904b601180cb045103561198235025a0352212c34706050e5e5cf848d08c10c4618083c484fb29cc212422f807a0a02110c1af034a0062084c1330211080e09783930c05065e24584b28203122c231408d82022c7c5994057843e08ca01fc2c11539009e29b8242802b1794332865f099a16cc28e8397086e023400a8057062213342d5852f0c4211dc2ff85e90872183c013825909ce12d425483430499009e32f83110c4213342d5852f0bfe17a42d985830aa218bc04680150886197420d84410b5a14742b985cb007e08cc1118221045e0abc0cb819504fa009c10184e88873087c12d8232886f1544317808d002a110c32e80570cbe13342d6848108ee024424586608623023400a83110902015c10784770cbe154431784430cba106c2458661012215fc21f40918ae616245a4809111a10c4602b808d0aa218bc59383670aa218bc04680150886197431b865f06aa0a44320409182da066c0ea40578cbe1544317808d002a110c32e841b177a17ca00acb750aa218bc32f808d00fe00242c48311002a11dc107821b00ae120424586370cc2107c229842503360bc40ea81d70cae16dc1ef8074802b02342b985510c5e197c048804d0096011c00a85f3140a197423982e30c6e17a42ed84dd07be195c1818a6905e2198424584be862302342c485510c5e197c263808f00fe013402580090c4210dc10a85f300ae095c0fe863700ee2b745278a8513ba2834240848b0872153c1888660886f197c26685b30b06023421b84810916198420f843f8bd210fa21bc08d08ee197c26685b30a3a12cc1cbc1f90bfe2ab4117c16d12b6176a10dc477041e12ca046c6650cc6023424084cd0b660b6c10d849f0c41086e331865f011a13342d5852f0b660b6c2c184810bfe17a421f84c30466096411b827503f21272046c6650436198c048808d0096131c32f84cd0b5a) (ReplayFast.packedGroup 6 0x23c47588dd0da20f8c12e408f888a01141e6893d010a023c41d88f311f623d411d8adb171a23d447c86d307c60de4478835714522a9411e8a7d08be2aac0c5843b14d508ee47d88ef079a02145c6841b11f2021436983e306f223c41ab8aa714520ecc11d8a1c811f111414f893d011e08fc49986df07520f8c48e423f847e24541d4890b07c61b5a11fc291144e0f341c3839704161b741f1837912320d5c54e420b810a106c2fd85530ae2021411d84ec811f249c10583e30db501160528045060e02141e9808f107623ec5c6813184aa137423887a6811f08fc222829f127a02141c3808f108e24ac49284c50836289c53d82410641023e1c3823f07a61114175829f127a02141388291144e29ec1cb823d02620bbc48c85a3011e1564189423f88ba13720f2c25504a61e5a022c045010a2e040f288e111d620e446e87a507a205a20f2cb81053e021416083d3010a11141388279052229ec0f28a27072e08fc54a84e508d10e5e424839f10790c46129855285df02142a94045808a029647588dd073e237a022c0a51702021402282c1907e2434477890f0f5616441ec82550aa501161e9829f010a1114138804504f320ec47d87a702d309545c6404582d2113c1488a951536079453182ed05de078c26e845b15422d3454c843b008a15542444271831a23ca12ec3a911c5082e1d48916814b07bc14f84dd08e206cc22284e3001e029436b86d30db61b4414881e4814b033c05241e5953e2a6c1d88a26831b24041cf892682c70a4453b4085899e0214545893082bb112c21841478896058a09ec8fb0fae249a042c0850741041600483110045021604283db07ea0b045a384dd020a092c22d84e6826f122c4a44105820a04f409b8898827b04f409bc1370582099c042810509c2138c59a818908962ca45208217056605740a389e1139627740c687530876277a0aec46d02c5051e22589e313961d443ff8183124104f609b82c104ce04142708189125a200c49987571652060c1028217138d04de267892f1262133c082889704b21d5426a820509dd021626888ef010a1964485409b8a4a093409e8460810b13442678911122a0214240848b026e244a042c4d1099e2444160808504ce06bc125408580121344267891105822ca43d58105112624543fd890f07fe18ac314862d09aa02140ae84e707f2026404d82790402082c09b84cd03ca097424285b50a02153428b814704e109e626884cf1222244c23589390dad0576004808509a2133c48882c116521eac0828893122a18b426a825904d2082c04c891306ee11ac0ae84b4810b1344267891105822ca43d581051126245404283f709ce09641058913042a0e5a105c4d5038d05760fc84ee826f1344082889316ae08143a741058012041409b83f509a2133c48883f707f20b04130824f176e1fec48781af031602640ae827904161d3c2258183139504de2688137122a242c1d188fc826f041416083fb087e08dc0048261049e16745ef8137035e2eda21fc4cf087e246a0cbc46b032d041608283a0887f2f2c498410585821344082830792b22452082c26109ce092c5788107020a0f6c1e285a914fe11d4183407787b601da171c46f15f50b062698151909220f41cf883a819311d4574408f89a22b3203fc2c114c101de1fa841280d308dc0a8404d86521832004c009046e189c2e9404b890210fa024c3e709b9011e07a82448083120c5e84015888e064a004c551001218c40048624802713445d840098bda17342eb85dd02da004c2fe84c7044a05f4004861b0bc619242f589e4801301fc04782150aa2186c026804b0092011c00482e308e6110c31a80770b4e178c2f88437002a190c12b81fd005201a41eb80c90a1613ec02089e7137627bc1188ad68bfb175c32540138bae192c00480130bba06040dc85d70c7517764ad85d38ba6175e2ee85d7019e012402380eb02a6184a2eec6530bae012402386070c21175e2eb839f0bb917362e685fd008e0124303c153160517f600a85fd0752181a122c253048917b62f68047009203c40a985d30c8a182406785dc8bdb012402385ec8c8b0e7c30480cf0bad18ee0b686470be22ecc0be86448c4f033c30446258c4a0eac1d2863a8c4b189c1cf86248c47179c125461f86a6232a30dc6230c3e0e7c30d4553899229da27bc2550d3100fe27b8a01007e2a9227bc55309ee27fa25cc4b90f860e7c3dd42a783be0a9c4b34b5b8a5a070a5a0c1390bcd11062b68440966707f410287e6965713242658978964f11dc2d34b1f871222aa58ec15307c60472589c82b11b6096c4454b058dc61bcc1cf86e48ecf0e7c1d4876695ff1dec39882010e950ed61e9841f09060ed2572c5c505c12b7626883d314ed2aa604a8302932f0ddc25a439992ea26b44cb839b13010e061cc8380954706ac58e434f80c60d3a3dcc3a507561ee21e3c3c709b6118a542c70307b21bca4a6c4db129905de23d8443085e05dc05c431387d22cac1894a7393ee29c614d844a94df09145b7848c94db1324467453584b614d41224a6984b61522516c681040a1c9a507c25f01d5091612d8244909f212c1d4884e8f670fac1ab849e80030284000423387b608ca1cbc46b072d0fbe04983ee8c7f0dcc31f460388fa2bea2fcc4731459083e0e68afe8087083c021410188d6)) (q (ReplayFast.packedGroup 6 0x10e02181158daa02961cf86e0808700140218ae30b8227e2021c005011a063405288fd1122237c1488115120a010c26e411589860fa42f94043927a11c448180430f5102960c684dd014a0a7c08a839f11d50456148839f129a245408a8930814b11c449e839f122a2264475813d0f6224b4021c25715b9009e0fe81c2800b010c00280c7004d023e24581f0804f00140528043011e1b4c013815111f623c41d188ec804f1b4c47d888f03be23dc1d082530c321fdc3d3821f04b613340ce8026811f0e84004808f000a010c1fa8b8b07b6086c1bb8363175612942734027804e16b20efc3df168d054600483df07ea2e2c50484dd095a0ddc1b18bab1611043e1fa8525020208741f9410d883624d2042c10d079100160528043127a09c4101810f03be00141fa83a0800b23ec002891f07aa200c10f815111f602144848385173624b2002c0091006087c31983dd094e24b410d841b06b62eac00284e70f6212041f98b3501ea091c49841df87421b8447d889904a6200c12d8ad30f62079449881df070a24220f2c3f51669077e20e819d03bd043e0f2810f11f107961d0800904e2010c10183dd07ea2e2c0f284a704360d6c1058bab0b26139c2c48b35078a120417589671515086e1fa841084170024253835306b6126c5d58b9683cb010c1fa820307ba02940f2820b111e104c0a18a690fed082e02180a5040607941fa83dd073e104c0a18a5314d21fe20f2c60303c9080e02183a102ab0fd41ed823306f9023e1d0804304e202940aa808f014a0214475813d11320f64188892c811f0f6c1fa808f07b222343fa825b165e15220aac253047d04c60678b4a818f11d457d40a59092210402180a50c060b8c3c481311089029641d883904762102021c043014a11d40638202824f01c4388812105d62f4a052c043014a031c477883b02aa23ec479893d04161e9c093825904360f3c03488f08437023c47d41278fee055409388f708de080e56886d2824f087c042841d033a090c29c8203024d082e0aa808508fa13741e68b8c82ab09543d38ad30da5031e021818d072e031c48a815107a20e1c49e80851006087c0aa893108de082a0efc21f010a090c2c0853882ab1074565415184aa1ec456986e0818f24f4021818d018e0e5c0a8821b0f56077c237891109821d3a0a8c08507a214541c38151024e107411e846f151505460a883d10f020554237880109d605c439940c7808606341cb8255018e1eac56986d6818f010c1c38255127a090412e81510f5e1074063415188fa2b4c0a8425d8f022b4c34e424188de08f65688151957e0ea436c413189821cda052c043014a20ec47c88f3111e04c41e686d30b8223dc57187a7033a08f421141319076094c479893d02a223dc2758131047a1e9a098c83b04a611f40984151927a054211ec1710e99054623782530263021455f874d11e2081420440a5808605440528913122a224c09887fa843711f40efcabf1775029649e8043014a05440c683d1010a077c10d8899126213ac26c816d0a7a200c10f825b156a2dac0cd87b10dc2076623e807103b1086e021815103be24f41e880850ac1077e0f2847d03bd055655f83ac814b010c23780a515a21b5a098c25304b6133436b85ad0b6a14dc2a68ab504da066c0fc8201023e1eaa052c93d008602940aa813084172b44370415587a211bc0aa81df010a2e34496415587a20e1c042841b02aa087c56581df84a62b4435e415590060e7c3fc413188de20fc42483d1105a02142008ad10c7902962378ad10db5027e502817103fa2d6c2bd4045843e0cba021c0a5008a0544021809e824f087c2c04043860e09c449e8131024e23dc47a87f7043e080c20e82f1010a1604286858b0aee11545c28b4903361e9c0b68042824f049c498841d070e0a4404281df0ae213b410f8802826324f4098815504070e2447641558fee087c47a841b091624f4042850d0aee2d24224874d043605c43d34131810a0a441c38127125a200c20d821f0641049e1c382410522021420d839f0642087c3fc409f813e0c1a08ac2f106a630441a0849f07222a5a089c2f1054d027e1e98151127a027c47d888f010a094c2b0409f84e208fc0a8893d04a60a441e980850a2a15bc2fd825c808b011449e809f11c223ac41c88e711ba23941c3841d0fea031e2cf8b74813f011404f88ef11ee23ec17888f512fa23e204fc045053e24f422280c70226027c499810f873e241a04fc291013e24541aa890e813f0f64148809f021e24a449684c307520fa448c81550db9043e1c3829107b217ec1058a270406043c511409f810a0454188809f11250456494889504a6233a04fc0850622225c178809e82272434491892512420e1c1788483083e0ed413e8a2f07d20d4c48b8aaf0db5031e4228841107e211c42182f10522027e24182a6808b02942228045021e0a7c11e827911de23e447988fb07a6023c12981310da60f8c08a811702260de44788357153a289450c8a1114660a4c05b809f024e031a13cc045088a0a7c138810f0522288c12e829101ea17ec2bb85b30406133448a42038af215742b8855f07b20e1c57c83b7071e0bb41c9812f0406144c2a183f106720ffc1bc8a9c84bb24b4120c39f120508fe44c839f112108f6420883b047721245cc8842811f02145c64045808a) (q (ReplayFast.packedGroup 6 0x8ac2b28ac7050e040c08a8ac1099a16cc16d81730192169c00287b905922ada064c2c1023203220b9cac7050e04541b283e10bb2104408c80e307ea162c19641618aca040c08a83e102a6033c55d811d169e03ac2ec81ec8263054c0984115899a16d42a685b30b0616b429b84cf022a058425c82570c020cbc5c68b11080e0d8400c855d073e219a08ac339022a0ce420e8ac902da2b1c14384cd0b5a16240ec83608207159408181d3074a05cc11184cf0a2e0d62111c2570a020e7c34641d38206159426685ad0a6e133c25c82570c022e3418286e900320db20b9c1030aca13342d684cf03a60e940b982230b8e0e3a0b9c57302e50e960a983e3019e2aec1fd811c83a70ce408ac4b909820cba081c1d3073e040c26685b30b060bb408a870d0cf21ed438441d3820613342d9858305da04540e942ed819e2cf208ac4cd0b66160c0b081770c320e941d5811482c30e840bb8975065e1ed41764103899a16b42b9810302c213b40b9c39f02e61b92276c4cd0b66160c0e9c7010cee1ed437e41618bae054c06785d31575046e58e8153023503e64ad80f901fa074a081c1b90aca175c2aa8619069e133c52d84cd0b5a15cc0b0839f020605ce2c2870682c313342d685890b56133c26386e30ba21bd437d86770dee10745638ac902e60e24178828902c213b22ebc3610ac20ce2111c5011719058611181608ba70f8c1b7c5b712b5046e55d895b02360dba2e6c17d16f2116c11580cb10e60a640118603034d171e33b84c10d15078659284e682c32c844b38b1503c205821fdc02b14910df61be824a874b1bd41d2811486b313342d982db099e2e341fd8359069d169e4b183a511f10d661fa83cd0822187c1ac45658aca169a2d4c3d10d89169e361839f0d8101f62398371088605dc2d38b17028a01f45b185a3869216c228ccb6304260d2428c459d873e1b0a2c8c28305c1162e57782e0893322e424c417796f205da0d3c1a70b03094409d80be87670ecc0f8864e8acb0ab42b2857987c6054c0678123023a2d3c0758b3d0c1600aa2b2ca53055a054c26685ad0aca17642b9839f117a161444e4565915e158626685ad0ae615645b9443f887e1e7a2aec01910b510d6221843482270a44089455982da256a2aac3db0a0915262a487bc8aa329543df826c8a93295412d88608a8705e44ad45398e920ea43a1452390960d5c42d4517971a0f345c9451384a6095c39441f383e6062c12543318bde08fc19843d792760f5c4b9450d9276004c4b4450b8fee0e94405450184ae1a2a27dc2570d05040e20286e4802f005c08144ef84a629ba064c36b01910e0e2638b2a84bb13241c1424f849e0972168c47105a107660ec89990e210d861b083a907461bd226ac9c30d651316262879b04aa20c2262c25704a61e2a25dc6ff073e1c2a259c25704a61e42256c6bf04ae1a22253c6cb04ae1a52252c03b0549127e35083d10d49082613482670411126e1cf88b289332c7c454448998220b7a1b7c0f903a7074c2d4430587b20dba078c01f060902f607880bd027d121e35487230d2e1b3430086b888df121c237880e890f0ea41d1880a86b30d6437e44858dfe0f64377434f8dce0d3c58243fb87f61c02079c811073e206205ec0f3017a03c2237c39f102d117610181c90275040e125824d034a040c04c417782ee05f4065822a88b705ec068822a8847134c267873e871f108c37d42ed85da0e3c4b84339930e0ce222ac0b90a450d6e1ad86c6889f1dbc1d48760888b1a4c12b86c8887f095441a443b8876095c129877c88771fa412a877e88470f6437544138d420f6434f4281843e0a02054c0a91751036608180d888130534075440188f22bea1fdc3d90de10fc640683d310090f2626984cf0f210ed61fb809887670a6432043b181aa171c1d6c495060500d601a803902450e5e24884b08727014c075438f873e26221bec25914a90de63b1839f0ed10dd623d8ab2865f1d9c197436f875215921b6c8570746216a156c2ad11760e7c45643618e0a1be2040c08116010d761b7835d01310d6e12b869086b30f6437642ed87460ea44af4181804200440c040ed89a60bb2016c0ed01e200b4549434f87a61bda1a6c36106ea0262036c14f0132080c0364339897625ba197c75d07461d7a189c2570f1d0c1e23a89c085df136c259426184fa077c13042ed899e220a160c36b08310a9e1808460822b0454369409b891611ac04d4281833a294213ec3f90ca109c62b8857d11a109862f4809883cf020c56f41578932139a0a5c19d08a503be08580bf0b2d001600283a0808709841278bb7049a08dc51c8b4f0b3a2f7c11481c901de059c0f3814b02ae032c2438023036a0c041384005800a010c1308068801300241a74177801205da13cc009069909c60048a42845f0024117425d801218ba103c009040d091e0048baa825b0024096424380122cb2120c0091741053e004814e847f0024140423d80120db211dc009130508ce00483588173002405c421d80122c62105c00916a508260048b5c826b002409a4203801208220f8c00915a90266004809883bf00244c640238012008a0e1c48b165106362bf87ac814b16242bf404380861b4c47988fb019e08ac0b68bb311e9010e02186d5014a010e02183e30741010e02183a082a3181455b814311d1) (ReplayFast.packedGroup 6 0x26a2280c70f073a1c0a233c46708c2125c5b244fb89aa19742a0431185220c4227bc37f08b20eb458944f18fda20943c38821170a20a2157c2af16be106c4da44698492138423444ed852223fa078c0f102110a8609b82a10201139626984cf1111135e3f28a6d0fb9135612986ba88df2e0c1528556838b1364296853d038a1e5455a8786875b136422c854d0c0a1e5412d8786802300441d583ad08c2118c0f784e6875b00440078497092a06cc181846683df0fb40f7826b00422aa217ec46f055a114c1b642d185fa1254230403385a200cc4f641d588e20754233846300220eb21d5c4df084a1182153c303068a0eaa031c46300c60a9c011420b84d2082a1f8c3fd0a49088e1f882230b3913162b6854087a31c041e88714897717241f944b38dd2153a256c3cb1719071e19a82ad08de25d425c81c706d912162428ab4894f134c1b6c36d073e0ea4433449f89a6134435a449b89a2134c42c83a910d90a86235848b032e12c41508021140d071e12d81c689131a2c1e8868e890f21fc1d48862820b0fd41ed83f902090d6e22284ad06b62e641f844858336177a22fc8b704ae1f0222bcbc5089e02fa1ecc3d90d31113e04981b502750b3e2668b8d0b5a0d6c1678444854b095c278404d854a0134568444d92fe1f0443288150c0222da21fc9b316b22352210c20108a50dfe210837e88772d9c1a084b0887322140ce87dc860b0c1442a442184aa095c41b441384ae2b0a1bfc79504a61e8a182c8a710121edc300895482a325fc0a88864815b02b41bf42c991b6094c445401d803a0c120dbc45f036d002627280090495088e11182570d310b0e0a0865e857f0afc54e82c315310afe16482bf1549101e4bb898106ae24fa147c6b1073e13520eac62103a90a36146828f12f104c6098870287f716a4360428f85160a3c4a8428d851a0a3c49f43f987b62e721f8c5010d810f6612b86ce87af106c1e4c4c915cd0ee65b98b4913690eae24a84e68747068c170438f89a2134c43b438d89a2134c437437d89a2134c43a4359937213ac4d9431388ae1934333839b0ca90c1617b85c2859f15cc5a442cd940e2b6c16f42cb85222602163c28309110b1627b86ba857b113415e8004815702ac3bc427988da09e215ec2bd059a0b2450042bd93fa0b3c54e426f85662ee401f41f5831607d406a42198432098c13b424581aa11220e9c65b08c502be0578ab080ff01fc0e9407380e60c2a05ec0bd04ed08b6241849c83a727d44f882bd13e501fe03f82cb058a297203fc07f14cd070652281c1149905ce163850e82c31dac155877681571d6c178876c80ab0e8411b85d502360ae4055822d01a201520a8c19d0f8104c61e88716823b107c2418420823708dc0ad80bd00d103ce34289e880fb19ec1e8867680b3228414888ac808f0164023881280b3016402386a1073e1a8a02cc07d0af2016203ec04701e61a9c023805900fa03cc24f8413079a0fd42088365158e0014147850a81e701f41e680cf00b2054c091811d01e604c44fc893902360c9455783f90b2e14ca08dc81b064a24e2079c05902a6011c03e8077100e0fc203ec07d01e60164023811b1582032208dc13113f210ea079c04701e6011c2b084cd158e16b42b9811b05221a7a08dc81116e6156435040c989f61a6a03ec4cf17190166237804780b2011c3058172808f01f40b980c9098e046c26685ad0b5e14dc24283cd02a6033c0a88047023905460a981510bc2214c1ec886082a3135c4a3850c823722941ec88b280fb01640b9860b00f903e60c189c680fb05840b980f90192054403e84cd0b660b6c2da854d094e131c2d7851503a6134408d41d3899a16d42a687e30f9a0fd43978551040a09645cb8b5680fb032402c817300fa2a2a0a8c17301f20e9208dc71302a21c8a076c16d0329016606480590e3a03e40648059094e03b40b084cd0b6a15342d685370236074c34a848506260f4438986b707ea096c137826d02860804525848683a7032407c816100b2046c25381d28237129c26685b50a9a16b429486950cfa29540fe8171077101660768161099a16d42a685ad0a6e03e4064815307c6033c55d811d01ea091402c87db110608ac3b9820f06f901660b084cd0b5a14dc06780ed02a60f8c08e80f5048a2aec033852901f2032402c89f9074903b607c80c901da1c7425384cd0b5a046c0ecc6ff07aa1c6208dc20d060a05c422740ed82c213342da854d0b5a14dc07c80c9019e0064259811b110603b43ed825b048a2d8407a8143171a0f3408e411b81f203240b08019019e13342da854d0b5a14dc08d83e503b20c1418983d510fa096c122894516c10c4e26685b50a9a15243b043058faa0ea43de41d9819203e40b080190966074e26685ad041a2e3426983c902e21cfa02cc79100b21cfa08dc019096613342d6857302362e341eb83d907aa252a08dc4bd09a6046c42940f981f2032425d411b90c22e5444140f982c213342d6853702e603240678b1d01ea09140a98abb01f2046c1cf886881f303e4430417382e603241d48b7a82e703244b983a312c10586064849b117d04661d48878822b13141d4843f04a60c4a081c25b174610e2036c34d00d903262b28103022a182c2b28103022a2b040b0822301920e7c38384cf158e0e345c640c982c21bec20e8ac902da))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c4fb844b052e0b641d58416801f003c1144381808e052a1a3c10f0f450d061cd882283771ba42c141b393260e6c4bd4149840a274a09cc1490ef5043e3f988d7118620dc10f841b03762812042c10f0fb1003e09c8085046e0be400780470681043e1a389aa801f04e408781b3026e08ac245846b03a62d1c00783c1077a14941f683c686f7062c08042f9865e07ae3b8876b07361d920d9c10f027211cc57d8139021e0be4042823703d606cc1a0436b88aa0e821a0c6cf0297052c34c433d83fa114a17cc085046e0be4047819d808e108c3a587310c6e067217cc0850d0207ae11b80470367122c06a84bf05fe06cc04183c3091e110c1bd41b396ca1ff40d9410f8272021408781eb088e08dc10b833506c21a0431b82f911aa22dc3f988d7118620dc1c2821f09a62e6a17cc3830c6e0be40a0841909090be626989dd040a09f60fe879283d708dc19a836117861a041c183150a6e134c2598515028214c42b7850b091a28143c3410f846e04e40428335021e011c27284210c6e1a04265854f0afe07ac10dc0470fe6235c46d87b511b1043e09c846d021e061617c818508ce29ca087c139010a08dc374810f0d9e07ae516853c825f0e6c4a1410f82720d84042c3af046e0ffc1fa8085021e011c0f2836b07e62d3c0f5837106820a7c09e84491532285c54f8a23067a04bc1c041eb87b62e4a0f2c3db043502161ed83f5046e07ac04281e5013e291c002409f808e108404f839d1185027e023850f0d021c8435d8725013e1a62084c52f00ad0216223815507b60fd403b827d01d202141f982830212022c17241eb83d6182c078c3db07ea055403b827d082202141af80f107e507ae2368b30827308dc09c83fb03d609ae130826b008e1b3c0238bc70d32122434043479352027c4d3426b88ea122c183844906ce12d45b1814507fa14940f4826a860f122c0cb84b116c605140598b5507e1098604980470d9e1a64340814b83fa052a049c46b0916040423081ef0a4a0d1c21283fd0042024c0d941eb8272101411b813907f607ac0238699070612da0f5c5bf08d6122c00883e106d60c1c25a844916c607ac130401188d60044080865b04550fee09c83fb09e613ee0d083a082971aec355814b0e4913ce1fd813907ce2e4a1fdc60b02720fec11b83d10d3204c424c44b7871e1c5c37986bb0e421aac392850705e2165a256c803073a207224fc47306e2110c25b8b17033e05142d144998d9e0e3c0ce848983fa14f20cec7790eca1cd43a0819d099613ea1fdc237008e182c1e8c48b097e035423983ad83de14941a2843316ca2b641e14139846e04e41e883ad07f510660b88698821b0e3c46488d50e961e8c3f988d7118620dc1c484c902190fee3678bc7071e0cd438f84c909b213cc39086810d76123435543ad87a20e3c09c8237066a0e0c39383fb0262050420c813107060e3c1d681430bb2140220cc74b0f461fcc46b8837093204360b8810c87f708dc1e8813907060d3c19a8b0d0a910f4611b833507a2127c25643d1846e0cd42e383fb06fa0f445c643fb898e0cd426685ad083214341fd854e883313342da854d0b660b6c19a841909122e3426884d30f1910663028ab702860d4c20c45c7846e04e425ec335071b0d3c2668b8d0b5a134425e84d3071a15cc42c8b95109904e611b8139027e1c9c36783cb0d02160e102853d8e061aec35584cb0bb50a9e40f87cf0bee267a09fc3cb027d05263bc87770e621d0457f814884bf1ba409fc335093e2e3209cc22b02da08dc19a860b0272011c33286cf0e4e160c2108131099614ac26c85870a7a0c143908c010e4904e6115860b046e11b42338283028e0a9c2d385c70e4e182c2368467028e0a9c19a86cf0c160e3c09c846d08ce051c26e83cd050605b409f825f082e137c06a819b07631c0c34c8a2d09962b0a09fc38f09ba0f3407582e114260d4c56c801f027e139c240834b17050a9e14b82a70761171e11b84dd079a05b419a84cd171a16cc26884d30a1a147439d88710fd617dc3c645a9916a0e7c46045a781d2103c17042a783de0a9a19fc1ff16ad02b616f82e5067e02b22c2c5850fb11676241841f01e5165e20f82808b171e0c0c187ca8b0b1dc44d4888103fe05222b2c38f131e266c1c48823135222044d3843f843e2e6a1f7c4d109a61cea0abc3ef16c901ee134807a82831f742ac843e812b093405f80950282055a1acc51506b215bc1dc8885135e1f742b289b08b07268443b87d113461596100814889f3087c27c442190ca205445b87c113020544210456191161f9c58989ad15d626e2287c8d50a1e2df428b455190ca154445b425d89e609722aec38309ca18dc4328815116e054427d45598a5a235226ac4d50d9d15261c7852b0aee15222a8c7c112f226042e5897e890b0e0c19a852b0aee15441c183350a5615dc2ac84d90a7a12145a48720890b209424280608ab3221c5a488848aaf1c0c387839b0e35154630b88d48a931c845a4871e8697132c38142a589060a92146c34b0b6104f6146813c8a6f21ac440839b10c914ce4c889790736269a165c2cb12ad043610f810c8a5b221412d88248a2f26c44d989af08722fa2030c8d51362221441280610fb910e621c89b08a1f20944d888850c021f72280c5010009143626884d31065142e4c9897b0736) (ReplayFast.packedGroup 6 0x40c35d412f808e135431b80f108f605f405780470c6e139426a86bb0696153c2a085470afe2c1c2f2821a82372de459e80cb10e629c41d940f189ca1de43bb87350e821dac3b2841f043e0e142658aca808b00ec0058ac101e2011c54284e509aa1c0c2b584cb008a043439086ab09aa046c10f8183083e2b8424187268237046c4434045808e1de43bb8735008a1d0208ec9b11366269c4d788250b3a2542081c4c90a9e145429885470afe15bc10d81030771046e44584c50f69040608088848213060c3904101936226cc4d788250ab20472079c41d01220632063c815104e058c404409f8e3e0be438180550522142c2fd81090ae10156097894e8077002c01d8055013d02be0348814813f11c45988556803b1dd400e89ae80ab002c01d847116620d8201dc03b00aa155a034c341103901561b0803b801600ec00dc01b00a900ee034803b001611c426e83cd0a12027c381871f0ad60e3c1c180af104e1fcc1888808815f0e3c10f86f305220c8420d8720813f01a426a838f00760e0c005847109ba0f342848887110a21940b1885480d3002c057809e80ab01540ad8069046e17541318265040e077c1fb8416817b0e1c3e340af80360154238811b00d208dc2ea8a3900a6091c0e4849508c5027e01d8509051e0e3201dc00b0a1205f40ea81a90075023e05c844a807705f43438509167a089c01d80cb01ca0b6411f813680cb087c38b86810d9e1c3c390838904ba123200ec4ef11a9003e2fc83a08017027c05e801d00aa089c0b68065001616ec06383cd02ae06841c181010cca003c162853316361c92007c665015d002e032801d013e003c113803902da002c05e86e9011e196c08080f3058a13941c1852b0aee14cc0b4cb490a1503ce37484b916ee0db2047c0550196052a032c00f013e0074113803902da02f404780650706196c07982c50c6e05a42ef84e502921504275857d0a2d05a61c1838f0aca14540d9856f169214ca079c039088e196c07985df05f20ce425c836d0982134c12a81d9171903ce02a80f30b4a170c18e828306360b7a032c08f013e0074113816d017a10040ab806501e60be41cc81490b0a06cc1d786ac81e719941e580af897205a41b6408f813e00741138055001e023c0c08447094a0c340718053043209ea047c0bd003a027c113816d015e061404782f9073205242c280f3036506161f384dd08da1a041e18149932a26ac1cd897e815f02f41b0408f844e05e423684dd08ce01941de81b707da139a032c46d01aa138413a80af04ed00760a4800f013e02f400e8065011e067417c8185070106761c188d50e9620dc45b84d3068d0616235848b01a2074c113408f808e023c374833504c1052600e80bd013e003c0a480cb06260e842fc814b82f211520a4c149037606140ce814b11ae1e8c46d83af11b1061623c81848377052418a81490d0206ec1cc4149808e11b40c283350dd20ab410b82f9171a134c4e9814904f9007605e8065003a09aa086c0470e49019605e81c70aad007605e809f001e032c08683c700ca00740f88226821b02f42ab825f017b043402a80bd06e2056c034813f89c6105a05ec10d0016027c0ad8069017a1752086c00f0582043400780d1070607a432d813f080a0404150413f801e043422382fd027e0f84146413f897a2a1409f42fd85fa14042848046851b17641b280e3051a104217ec335071a14020f4c09f044d043604f800f021a002c113817900aa032c0ad80690baa115405ec0bd04c609945f08348821b182c007810d03d20b0625d807683d3011c34c83ab0e0504362368b3108da027c1138467021a0eb4080410d88da13741e6810d027f1a6434084890d9d043604f822708da085c26e83cd02da0cd4086813f099a16ac29781e9171a052428641e98f421e4c3ef848d0f0904fe19a813f01aa12045c6833f06f904fe26685ad0a52066c5f8837d17190436086810f8e560e7c396410d88da13741e68335099a16cc16d810f01aa12041bc8bd10219043e26685ad0a520f3419a819b06f21634086c50d1719027e007822506d6027c51c822501ce04342ab804705c604fa086c2c105f20bf434c83a105820be408686e9066a043c09b837b168e0a0c18083bd094a1494170830d068a07a429f43458dd21c7c0b886bb09a60d141eb8662868b28ec51b819113d5043e1c1855d09ca01841c0810e85fb011c235848b08c6066c15684b903fa0bf2160c6e907060cd410b844704c20c5429b81eb0e4e134c1028699028205c451e4261894e2e32086c2610219027e1b5800f044a28e404f41ef8f0e1f843ca859f0afe1ed204fc0e501ce01dc1c1809f058207bc150c047096e1a620f7c46b091604dc1508463050607bc224852506e20d14170409f821a14242ec809f0009043619a834f071a1c9c0868699040214f21b5c00f044a28e41b543d18f0e1f843ec859d0f6d0f0e393872101e7107c24183af0f0e1f6407987b6875f07fc241849d0b2616542c4857514061ed43f6436b875e003c11283c306d610d41d0436b801e08941d783c301961ff4189836a87870f0c1e3c0470aad0f0e34389f708960a6c1b086810e4e06ec36743af801e089451c800f0c16039403b834f075e0f4402384990d310ebe007860b01ca01dc11282d9008e108434c83ab899612da16cc07708da)) (q (ReplayFast.packedGroup 6 0xf7c5a380cf00be03ec06d8be3010e2b1425f806303e2051c14e8686810f125c24a809880cf001c23885ce800f002c5858006803b1d0400e879480b320544c0897b021a25fa013c7e707a21f9200ec88b110e0ebc4444011880e26044bd801103fe060c4e289c917c22da2008c40717e62602003c007002214141e6800b0c3200742dc80cf045605b401383150ad60e3c1c180590a6e14cc03389531012106c27c848c80cf094c2b5838f00ce0a441c78aec80cf205421f897a80b30e3c1c187770e6a1d043b2876d0eea106c10f82530a41009e00580cf0022001c115816d0b72007430c80270cde01645d983a91161009e00580cf0022001c115816d0b72007428283cd0c32009c2698a5a804f13342d6857302322ecc213885f05222142008c00b000e16e40088047004e2f241bf801d00ce235c4648837114e23543d188d905e2021a033cbc906fe024c03384c9110a209421c833d0fb9019e1bf866500c2153c28a852b0a8214c42b78587160e056c18284f10142180403340a1910e28143ca409397921ddc3a087750e6202ac3bc80878992149a013c00b000e16e41d24011803a002c00385b9019e004200ec00b019e2cf4005800708e624e42dc8093008e199400e88d7119220dc3f988a7116e1e8c46c841f070e0bc42658280803b001c239800b0b7224e40498bad008e2e4c05783cd019e08ac0b68b43003a132c4b6893f12fe054417889ce803b0dfc332854f0a56150429880f7160e1134182815b003a009c033c7e1091a1e1a00ec6650f2a007427f405b911620ac10f856080af1dec3ad87710eda1dac3d98778803b132c440887711120e1c2018ace800f001c1c7800b019e021c1f280570176007446b88c9106e1fcc46a88d30836087c26483cf116e0e1c28883211736159c143812706fd0076199801d0706222c415877b134a26dc4c089b3091a0e1c20d859f0a6100761c180cf07ca0e3c02d8071169604840a180f5045605b40338205003a028444385db104d0286102841b16920f242bd82530a3e2ab43f6401d910a007441240678e6a1d04129853480b70e0c223821706fe050407c80bd09ee14ac102841b0aa6050c2bb82db142a055c56b8b4507921834502849d03f60e2c09480a102de019c2fa81ef0676016c0e240bb888e002c067893902a61764306800506520c940f681bf169a00fa02bc00b019e021c003838f0236182c1bf833300ae236c46b87f30e961e8c45b818303fe132c295822b0a3a03b202bc11b019e085c02b80f9017a081405d84cb102a10840fa8758817708141bf84f70a8214ac0a1852f05b6183424e80670902120c0e2819b01aa056a043c007071e02ec04388d7119220dc3f988a711aa106c10f84c9116e0e1c08940878176001c1c78115179204dc0438957130226cc1488176810f0e0c102815702c6094c42a888711022214148808682c70e0c0ab8ad70a5a031c12d885502c6221a09bc383026e1dd20bbc2c9136e154c4d9408786ae021c2fd41158016033c1f1815302460e942db822a8177001c00580cf167a0dfc10b838f01762f2408a88db11ae234c3f9874b114e1e8c0c1835703fe0ebc5a288d903ea271208ac0bb0016033c59e800717920e3c1bf805701f202f40bb811509961504237852f0906056e0ad8888817b221c413897b017a1f8202bc88b10561dec58989b70fce295457e805682ef11b41bf8bc9071e045426584f70a8211bc0a1855f160e120425f846305d6066c0e28a3500ce0e1c5fe83ba822b219440a87c1080e096c1d340f98e6a1d043b28731017b096c2658b58817715e400540078016011c2e0817701f2045424d84c7099a16b42d5852f0cde14e402c80bd075222c441887f111560d545d9841b0306087c144829302de167c11a80bb0c3a0e2400340bd8fde228c44f889b105e087c05e4059919a01641aa4115893624dc5c68253090e13342d68573030a061c102896b0a460ea442782910229061e39c83a90e79061612981198232217208ac87b0bf621e207cc00b019e2cf40bb893701f2143408a8b8c81f3002c0678047167a085c0bb893703ea061408a8b8d09a2134c1be878d0e8e21c407c87ea830b144c1f78b8c82ef011c00589390a1211c41d2415b905212344da415790ca176c40a41378eee1d043ad876504a6058a097c05305c104ae25286610455044e1488320821b0bc401d40af89ca1ddc39a87410ef21d943b680ab0e62107c2658387050102964c2899b073625b204fc71707a61bca032c7c507361f62022c2910de5006e3ad876d0eea1de408987648017006c0058556807704ac05287b480370d84005c00b003600ec0058047008a0434057800b00760114086804709ca027c30187030e3604bc2998065073621aa097c00b0076011408684fb013f011c0978537013e096c18a412f82ee0e82086c04715821554381856b025e043409b871f0d561bcc0ad81570e41056e148841d110e21ac43b81830bf6130c2b88391088104de023856b0e0604bc086847702fa1ff459d8177030e12b4379813702ae264c1ce892c82af132c20f859f0a6212343674137910e21ac43b884903060bc414582ab14be262c532412f808e1a02022c03b008e139426a800b008a18dc078812f070604042a7857f0b26086c09b8827105220ac102822c826f011c31b84e509aa) (ReplayFast.packedGroup 6 0x73c0e481cd005200c4074805305860ed420b402987fe190c21b82e70052103c0ef8599024a01aa024c0ab0036012c3bb403f967a08ac22d865703562cdc23886230276042c133801f0116012400282b500a22a8c3398a57007d014633580a9007d01260ef82df059a1abc232401d808e015c08e82af0ae21c942b687270d561ed4390400380a219cc0754001800e000400180c50b02062c00e83e709ba2e4c5a3804908ae011c113802101ca039c252868100b205145b185bd09560ff40d182bf031e16c448f40598ad60f641f38b4717b22e4c1c184dd0dd2064c1d08533029212a425182e10b8a139c12c806100b22b5a030c8a70ab622da02cc1fd0d31007600180070b02000400e84570042059c11387fd01ca039c25280590892001415a817280b30dc45728416803b001c001858100022d1c0d7801d028a2d8c10e8213017e0ddc09f824c80070004003822b0092000c1f3404997262d1c0498af502ce00ee22780ee800701840248007045605940008657007605145b1800315ea03bc0858179093e2bdc5eb82b70572092c133823b00fd000e003803b16c608ac0b2865708d6122c02c800314560ddc258866900fa127c25f82b300ff1b84355807f0e4100ee057803b049604ec04982670476017a01dc22b15ea195c0b38af3036a113c0778083092611cc24f858f096a103c01d40af803a2d1a03fc18300fd028e22887248143295434c40618092001c115816d0452000432b8047168e11ac2458059035e0f9c00e81f916c6000c515827306ee00ec25882590cd2018403e849f14a501f60c083a30891018626685b30b6a14742a6826d032a03240c1844480930124340405f88e6017627084b48093001c0008047168e122c1f3801d00b20124030405981aa024a024c1f9045208ac0d78a2b04e613342da854d0076096427a86748077093406080ea803b122c2358197096a265c1b183710816091410585248003001c10b801d0b02066c00086810d9e00ec0b6822507b2027c59989d113a61364561851f0fc22ab43c3403b800e00742c080010d020f6404f818b042e004c22b802b035a2ccc01284cb17b22b5c12c8094804b25b402c893e8027034406586570362012401140018b02062c0cd853b01a2032c10b8657008e06c4011803b009208940098a5915022d044fd81dd04fe038c01880dd151a28c454880011441004e1a7816d042e112c15d8013098e13342d685b30a5214740128ab9054e13442a74025840a163450580250331012611380e70326111c225846d052e10ca01dc657008e06c4011819b00c201f401d804902da017a024c21713ee0d6c1bc810f00922e3201dc047088e112c14b868702da2dd4294810f0b1a19fa00ec217000e08ac0b68165003a017401d8047013e2f64340802b013b2ccc1ec80670336092c12c89db15ad00ae02388d70056236a02ec01d000e08ac0b2816d042e017404f86810126066c033409384a204ec077405d82da085c1a7805d059e13444ee89e30f9207f44634085939627740c889bc80bb085c1a7806106f20b3c08780498402277201dc03b08da012201dc00704520d3c00e822b02f205940b6821700ba092c01d819b0d02019e36780670fce20ac4db81fd0306293a033c3d9040a277452789db158604243c3405d88da10bc27084e301aa12fc124822f0632030c06f8416807708ac18b816d0472093412580f50182066c02f803b002716a426384cd0b5a16bc294822317e21e7400987988077017c10b84cd0b66147401d8ab9054e13445c6403b899a16cc28e85ad0a8a14a410289e50076163450f8a15141a2a0c0cc858b00ba15a405b81e30462027406b83b680bf017c030c745073e1d0a02fc4cd06f216b4294858d021d016e102826d0a8e152c29482db0b1a1282020c3eb07290076223822b08520074024403b93ca16342c585690775007600382290456111c1a78179085610a4225831702ca05b410b865709ba00742278af5008e030405183d90d02007c02080eb05ba105c271824b03361c9c023868117b20f641d8803a80830c2402384dd028610342d386af09ce096412480410fce26e446d882b136e07f40c181c08083011c5ec80410077235c015c8d90fe600ac01d4041840a11642cd84cb13aa26fc187893e8057229c46c82f11191007600e802b01d62d3c128824d035e09a427181df082d00ae02982dd0586105c04383f701aa06bc04c401d829a05642d38adb04f1002e25a84e10499001e01580070c06002c0678a1b0016010401585b900b605b402f80bb008e143c264801d02720dfc2728551033a0d641ea808480bf002c2d0802a80b7256c005404180560b8c003402b80162c2c00383df00561414020805b00be011c17c8b890a6e13941c183150202094c08180c680bf002c067800707be054c1b78aba80b7002c5858067005501060058b0b05da00ae049802b0082011c17c8b89070601841bf84e5033a14dc2a080c70a5e12342854041812600ac003800b07be2e4c0238b8906fe03c40238b89004e011c1bf84e50842132c02d85410a5614bc2b682db0436056c02080bc8057024c003800b07be2d1c02f80cf088e0e844ad81810cc20c34015822901d2048a049c00b019e001c0a9881b157613a44ad405f8016001c049854300bd024e1ef80ff0199017e236800b000e))) (q (q (ReplayFast.packedGroup 6 0x1764026832503da0af2005c00107c6256c00585b7019e0f8c0a9812280170e940004003800e00044ad817d00062e4c23983e300162502001c0010b42000a002c267035e07da001c001019e001c000895b02fa000c00c80050013092c27080d4800b000c0048315000e00044ad817d0a863014001800905f208840cd801908da05b41d08399000a096402d845f04ae0192008c2571666104c265801110290076265840713ad0026000895b0006002400182ac801313342d68529033605f40b684b90b1a25d2002c8c50cae09341208b4f05a2053c1c98098800700044ad817d07490006001800700020024202801d0b0200a402382f9000a069c0cd802102da0724202847507420d9c01b4021808e10140c58657044e039c06580d1004600840e583a106ce0a5419b82e0804311d426e81db03260c8c19383a10a16052429984b505c2106c24082a9012210f2002c001000e00240018581003a00a40238bd9070610141e58475033600141ec8021035a059c11380e705f200c40fc814516c6085405980a7017e0c2c126828704b2135c56b8ac302e22352018c475074205242998367096a12043578a8f037900a60038657091606c431c80cb01a2008a00ec0090002101427d4009803a001c001858103360004014847d03562afc023803102da142c1cc814909060022018c581034a069c223818b0cae089c07380cb01a2008c17c81930742295c14a82e8805300742238007000616040c58001042e00a40238bd9000a059c11380e702620e0c0c987790eee1cc43bd82a50e9500a610b818b000e14242ff82250027004c17c401d800e000c000811b0b0200740b38457044a00e432b80cb025a0ecc14c863905ee112c270824d017e140c19682d30509007623c865701960ecc51f844a8007001c115816d0002195c001840508ea137400e802902f6070c0238031049604ec133835d05f2138c27084b1096a11240fc81d108ba00ec19b81490a660b845b9804f0fa500ee151831d06a100c6003822b005207240d2819b0002000c0e18047003a05b420281c308ea137432b803104d20d7401bc4b509020022018c1c3049a002424084e7068612d2004c149001214ca014c001000e000c00e840508ea08ac32b809302ce083c32d8005007a00bc04d8307035e09a4224835d0b220cb200ec0070002000c202822b0cae17340bc801d178a113c0d080c10052092c133835d00be084c15c80ea80532bcc591809709262e4200ec47500170c1c22183a08007001c11580010cae002c08d847d088e2afc00e804700620944125813b0182099c17c84e115c6000c1d08037161e0c7c0148a2d14ea2a240518a86800711f4193800303ad00c602381c900621c0a014c8d711b600a446c403784660cdc16f4031808e11f439280310d0100a63f9802911a900c628583990a6601a4014c48301e500760038001001606ac00e400b800e08ac000800b0126111c0c081670cb6001401e802f0a12005e18683a08017001c000860b08f2005c023800b074210bc30583d9045605e45e280f500522f64005844f0216007c06083cb08f2300c10b80310d0200dc0da824b04b2138c5998ad7099627644b6896507d625da01bc083012e01ca018c36905ba057c07540299186232445b804111a5005e00080170c82112c003822b0cae00740d780290062007c06c8233006e12fc1798283025e026201bc6af025e021a018c0c10c8207c408582f702660a1416b80ea805300740d782290cae0934014826909c203841198591097d00a61158657049a030c270863903e1007612584e116a1005e000860b00170a6c1d0400984e22dca002c03b1789000600386570002116c00485810196069c0c581ab0046011c005850508ee0f9c00b8031006e1124002843b027a2a640b0801d00522a6c5dc839709f900de2c081a506e20b0c05f824d09c618fc20b809901c60ac41704031979a0a7c13f8371058602fc12684e109c612d420b83510269005e28283e708ee116c32b817d10e610c411380e5002e12bc161841707ee080a00bc47706ea01d401b899709be105a005c0090002001c2c081ab008e15ac04f81a708b6195c0658023034a0314005801b004a005c08e81490ab6015200bc4470cae025413480170a02077c16f82e90562014c04c40298cd6183c1078192802f09a432b829f04fe077c27182e701c6105a005c47b02fa21cc14b815c8013000400b850507ce001c00080170386011c23b8b3d045600240058005053e10ec09e8a99003a2a6c55e82b904dd00764ae82ab13422f544da400b88ee195c593819f08b900260038657002e00040e1804708ee08ac59e822908920dc4161801d001200a400f82b102161174005402983860dc42b5847702da1abc25a867101ea1c7c38b86f30e0613b4392400986e20b0c23b86570b4e0b8420b805307ee002422e84b4803b022c085824d0ce2017200bc22b02da000459e801707ce2e04023801d03d60094022811c802f001c0008b3d088e08ac0ba8165045200fc02380290a020b1c00b8031003e0ac4024805305aa08241618a7880930ba41b98209049a0304204810a80630c342e280e905aa105a00bc45b0cae0b9416f805306be082400b82850045006e3bc801b0ef6120c3bb4029967a022c5e6812b053e09fc0248b3f045608a40dc8657034a) (ReplayFast.packedGroup 5 0xc0be8009008e07cc007801909b610a4239842d0d9e004412584e3078a2dfc05683a08033003c00386570002000c0be800915ea041c5a7807b00322e4c0a583bf0036092c13384e1003a007c28c84b4803f0204016401d800e099c5c9817d0cae089400e8b6304260d24075401d80be0bbc0408a0e80372bcc0f04019800605f400480470002001c57a8657020e07c40078681042e05e40f986cf16662f0c1ec83a1017210bc008824b04b2028426e854707820a1439282d3099e00742a7401182da011c34080271786066c00884cf0e49003e004800302fa001c32b800115ea041c0f883f516620f6c23983c505f6003c00bc24b01620822007caf30c29002600082e3000e195c0008003001206bc0bf817908da041403d800f0916026c00584bf04920bfc06586570452030c07083a108860d342d8400f800e000c0bf81790002195c0828557000605f4003817f02f2000432b810508da005c065800e802f001c0018001045207cc0be8217000a05fc03c865702f2041403d8017003e041c061824f01be038412c84e1097e0bfc04c80b506a612e415683a712e9005e32b817d02fe05e42368105001f018c240832f09720cfc4ba40038456089c00080e500ee003c001400b8916018a001c0070cae08ac11380cb000600040728077078d000e4fb868703ea05ac0474001800e195c00088c512b6002c00b801b0042000400b801b08ee141400385b912b6000c00c8175139a002c0b688c50cae094412580f501fa045c133802303ae084422e8243008e15ac5e483a1069a0ac40148025029214cc02a84ed014900a62b58bc905d60d441f48029014a0edc2b1856f02d100a64a8899d05e226c2012c97f12f225b45b9851b0775008611081c9074211dc1a6806d092212d200dc001000e256c00b8175139a002c00d83e500e2022419880210496047c1338a5680430f940388175139a022419888c50cae088411983a0803700044ad8003002e0064005816d008e006c012802b023a0084331829105962554241866c80430abc2b8856d0a160e640a487b500d1006600389cd1652138431140178016000c003800112b6060400b8019118a195c2dc846b0916026c183826708920d3425a8b630606118200bc0070016000400b85c10031005e00580070002000c4ad8019030204ac22383a1002e001c125825103020b3423440178302196c0178447002d002e00180070002256c46283e3001618645a38af50042034c088865b0496138c133823b08290086003800112b6000c005861907c6054c55d80351672083c55784e30495002e00080030016033c569895b030224e40a98abb00de)) (q (ReplayFast.packedGroup 4 0x1ec00680db0022006612c871f150a004a008c2250022092a009c3d909d6083446c854701410046591865b03ce003e01780ea801701ec1fa8b3108fe006c125826704760792004c003000a011c115822701ca000403b82f9150a0f640a48533083213aa002c0030002001c002847105c600240bd800a801300cc115400580020b8c0018007001205b40f9801108d6001400786e9042e111c18a801303d5003e0048003000a003a009cb3313ba0272002c007002211ac00481f3042e0014003800100f6195c0f281df02a90046003800100f6000c004800d01b6195c598800b007200bc008809b04ce004c10980ea8027122c0cb84b5069a1122008c00700120004001800b005e2cc437481f300220f6417c80130336092c12c82170706111c18a808516662b5a009c001000e2cc40018009002207cc0b682170dd2111c03381ea8023000c0008b310012003e374816d04460ce44f18b8c8017001c2f3800e8013000c0008007044e08ac07280e700ee002c23582170012092c1338447031200440c981ea8023085c223818903260cba005c007045603440658001001e06c400582170011003e12584e108c50026003822b044e039403b818b0025000e00080070cae000c0be817f00122bd408381f1001e0f7423c82f505320caa007c0070002) (q (ReplayFast.packedGroup 3 0xc004817b000205d41fa8b3107b60fe41e281cf00460bec00b4009800a011c1158001044e039403b85568007001402380030002001c004800b02da004400682590c6e1c7c0098680801b001c0048001000a000c005801100f6003406d824b1646196c0f38039001d00461ee807b0cae0fd40088267047a1042008c1e10495002e0008003000a011c113822b01ca01dc31b82f90016096438f869902e2004a005c001000e000c113822b01ca01dc00483dd0b760be4073824b0316085c00a4009800600140238001000e00240b6800b05f2004411480390cb60064125401180060014023800902da001c000800b05f2) (ReplayFast.packedGroup 0 0xe010c0038001011a00141e380070cae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18237 : (runProg 6 (evenMask 217) (s18237,get4 s18237 0) p18237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h54 h64 h76 h84 h90 h94 h106 h108 h123 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s18237 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5450 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1197,(R Z6876 u52 52),Z1197,Z1197⟩,(R u44 Z2459 44),(R Z4348 u91 91)⟩,⟨⟨(R u71 Z320 71),(R Z5570 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1692 65),(R (R Z7695 u28 28) u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,(R (R (R Z4919 u14 14) u84 84) u124 124)⟩,⟨⟨Z635,(R Z5674 u107 107),Z635,Z635⟩,Z1914,Z3382,(R (R Z5018 u14 14) u106 106)⟩,⟨⟨(R Z913 u84 84),(R (R Z5786 u106 106) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2081,Z3787,(R Z5210 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5486 u91 91) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1250 57),(R (R Z7255 u28 28) u52 52),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2581 u52 52) u54 54),Z4442⟩,⟨⟨(R u7 Z343 7),Z5601,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1760 u106 106),(R Z7817 u52 52),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4956 u14 14) u91 91) u106 106)⟩,⟨⟨(R Z703 u94 94),(R Z5693 u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1963,Z3519,(R (R (R Z5049 u14 14) u115 115) u124 124)⟩,⟨⟨Z1046,(R (R Z5830 u115 115) u124 124),Z1046,Z1046⟩,(R u44 Z2247 44),Z3837,Z5244⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5526,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1464,(R Z7559 u52 52),Z1464,Z1464⟩,(R (R Z2637 u52 52) u59 59),(R Z4562 u106 106)⟩,⟨⟨(R u65 Z424 65),(R Z5622 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1822,(R u57 Z2945 57),(R (R Z4981 u14 14) u106 106)⟩,⟨⟨(R u71 Z751 71),(R Z5718 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2010 71),Z3611,(R (R Z5113 u84 84) u124 124)⟩,⟨⟨Z1088,(R Z6195 u28 28),Z1088,Z1088⟩,Z2330,Z3876,(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5547 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u127 Z1583 127),Z7607,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2766 u113 113) u125 125),Z4658⟩,⟨⟨(R u76 Z580 76),Z5655,(R u76 Z580 76),(R u76 Z580 76)⟩,(R Z1866 u108 108),(R u127 (R u123 Z3255 123) 127),(R (R Z5000 u14 14) u124 124)⟩,⟨⟨(R u1 Z817 1),(R (R Z5757 u106 106) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2062,Z3735,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨(R u7 Z1145 7),(R Z6711 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2388 126),(R Z4136 u84 84),(R (R Z5305 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5462 u91 91) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1212,Z6974,Z1212,Z1212⟩,(R u44 Z2472 44),(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R u71 Z325 71),(R Z5582 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1718,(R Z7732 u52 52),Z1718,Z1718⟩,(R Z2851 u63 63),(R Z4926 u14 14)⟩,⟨⟨Z646,(R (R Z5678 u107 107) u124 124),Z646,Z646⟩,Z1922,Z3413,(R (R (R Z5024 u14 14) u107 107) u115 115)⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R Z5797 u107 107) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,(R u57 Z2095 57),Z3803,Z5223⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5504 u91 91) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z7390 u52 52),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,Z2599,Z4481⟩,⟨⟨(R u71 Z364 71),(R (R Z5608 u106 106) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1765,(R Z7842 u52 52),Z1765,Z1765⟩,Z2916,(R (R Z4963 u14 14) u91 91)⟩,⟨⟨(R u7 Z713 7),(R Z5698 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1969,Z3528,(R Z5059 u84 84)⟩,⟨⟨Z1056,(R (R Z5845 u115 115) u124 124),Z1056,Z1056⟩,(R u44 Z2254 44),Z3854,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5530 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1487,(R Z7578 u28 28),Z1487,Z1487⟩,(R (R (R Z2716 u84 84) u115 115) u124 124),(R Z4578 u106 106)⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R Z5630 u124 124),(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,(R u44 Z1829 44),(R u62 (R u57 Z2970 57) 62),(R (R Z4986 u14 14) u115 115)⟩,⟨⟨(R u76 Z785 76),(R Z5730 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u71 Z2019 71),Z3616,(R Z5120 u84 84)⟩,⟨⟨Z1103,Z6429,Z1103,Z1103⟩,(R Z2345 u125 125),Z3881,Z5286⟩⟩,⟨⟨⟨Z263,(R Z5555 u107 107),Z263,Z263⟩,⟨(R u127 Z1595 127),(R Z7621 u52 52),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R Z2771 u113 113) u125 125),(R Z4688 u124 124)⟩,⟨⟨(R u76 Z589 76),Z5660,(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z1870 u108 108),Z3319,(R Z5005 u14 14)⟩,⟨⟨(R u65 Z849 65),(R Z5764 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2069,Z3741,(R (R Z5162 u84 84) u107 107)⟩,⟨⟨(R u71 Z1163 71),(R Z6791 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2401,(R Z4176 u84 84),(R Z5418 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5467 u91 91) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1224,(R Z7029 u52 52),Z1224,Z1224⟩,(R (R Z2501 u108 108) u128 128),Z4396⟩,⟨⟨(R u71 Z329 71),(R Z5589 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1729,(R (R Z7761 u28 28) u52 52),Z1729,Z1729⟩,(R u127 Z2859 127),(R Z4931 u14 14)⟩,⟨⟨Z679,Z5683,Z679,Z679⟩,Z1933,Z3428,(R Z5029 u14 14)⟩,⟨⟨Z976,(R (R Z5805 u107 107) u124 124),Z976,Z976⟩,(R u44 Z2194 44),Z3824,Z5231⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5511 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1358,(R (R Z7451 u28 28) u52 52),Z1358,Z1358⟩,(R (R Z2608 u113 113) u122 122),(R Z4506 u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R Z5612 u106 106) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1792,(R Z2925 u128 128),(R (R Z4969 u14 14) u106 106)⟩,⟨⟨(R u7 Z725 7),(R Z5703 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1974,Z3574,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z1067,(R Z5858 u124 124),Z1067,Z1067⟩,Z2310,Z3861,(R Z5256 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5537 u115 115),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7587,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2735,(R Z4596 u107 107)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5635,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,Z1847,(R u62 (R u57 Z3130 57) 62),(R Z4991 u14 14)⟩,⟨⟨(R u76 Z796 76),(R Z5741 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,Z2024,Z3645,(R Z5132 u84 84)⟩,⟨⟨Z1114,(R Z6493 u28 28),Z1114,Z1114⟩,(R u62 Z2354 62),(R (R Z4081 u14 14) u106 106),(R Z5290 u124 124)⟩⟩,⟨⟨⟨Z293,(R Z5561 u115 115),Z293,Z293⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7633 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u126 Z2807 126),(R Z4716 u124 124)⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5665 u106 106),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,Z1879,Z3335,(R Z5009 u14 14)⟩,⟨⟨Z877,(R (R Z5769 u106 106) u115 115),Z877,Z877⟩,Z2073,Z3775,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R u71 Z1171 71),Z6810,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2426 u63 63),(R Z4214 u106 106),(R (R Z5433 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5475 u91 91) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1231 u84 84),(R Z7165 u52 52),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2506 u108 108) u128 128),(R Z4416 u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z5596 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1744,(R Z7801 u52 52),Z1744,Z1744⟩,(R Z2874 u115 115),(R (R Z4935 u14 14) u124 124)⟩,⟨⟨Z689,(R Z5688 u115 115),Z689,Z689⟩,Z1951,Z3470,(R Z5038 u14 14)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5819,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2207,Z3830,Z5236⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1447,(R Z7499 u52 52),Z1447,Z1447⟩,Z2629,(R Z4548 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5617 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1817 u107 107) u115 115),(R u57 Z2935 57),(R Z4976 u14 14)⟩,⟨⟨(R u71 Z742 71),(R Z5710 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),Z3593,(R (R Z5105 u84 84) u106 106)⟩,⟨⟨Z1076,(R Z5869 u124 124),Z1076,Z1076⟩,Z2319,Z3868,(R (R Z5268 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5543 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1553,(R (R Z7595 u28 28) u52 52),Z1553,Z1553⟩,(R Z2744 u54 54),(R Z4642 u124 124)⟩,⟨⟨(R u76 Z520 76),(R Z5648 u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1856,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R Z4995 u14 14)⟩,⟨⟨(R u76 Z802 76),(R (R Z5753 u106 106) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,Z2057,Z3677,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R Z1127 u94 94),Z6521,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u62 Z2365 62),(R (R Z4088 u14 14) u107 107),(R Z5296 u124 124)⟩⟩,⟨⟨⟨Z298,Z5566,Z298,Z298⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7650 u28 28) u52 52),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u126 Z2815 126),(R (R (R Z4912 u14 14) u84 84) u107 107)⟩,⟨⟨Z628,(R Z5669 u106 106),Z628,Z628⟩,Z1905,Z3353,(R (R Z5014 u14 14) u106 106)⟩,⟨⟨(R u90 Z899 90),(R (R Z5777 u106 106) u124 124),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2077,Z3782,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z1182,(R Z6837 u52 52),Z1182,Z1182⟩,(R u127 Z2437 127),(R Z4248 u124 124),(R (R Z5445 u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5452 u91 91) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1199,(R Z6881 u52 52),Z1199,Z1199⟩,(R u44 Z2461 44),(R Z4356 u91 91)⟩,⟨⟨(R u71 Z321 71),Z5573,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1698 65),(R Z7703 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2826,(R (R Z4922 u14 14) u91 91)⟩,⟨⟨Z637,(R (R Z5675 u107 107) u115 115),Z637,Z637⟩,Z1919,Z3384,(R (R (R Z5019 u14 14) u106 106) u124 124)⟩,⟨⟨Z926,(R Z5789 u107 107),Z926,Z926⟩,Z2082,Z3789,(R Z5214 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5492 u91 91) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1251 57),(R Z7270 u52 52),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2582 u52 52) u54 54),(R Z4462 u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z5603 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1762 u106 106),(R Z7821 u52 52),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2905,(R (R (R Z4957 u14 14) u91 91) u107 107)⟩,⟨⟨(R Z704 u94 94),Z5694,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1965,Z3521,(R Z5051 u14 14)⟩,⟨⟨Z1049,(R Z5833 u124 124),Z1049,Z1049⟩,(R u44 Z2248 44),Z3839,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5527 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1469,(R Z7564 u52 52),Z1469,Z1469⟩,Z2704,(R Z4564 u106 106)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5623 u107 107) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u44 Z1823 44),(R u57 Z2946 57),(R (R Z4982 u14 14) u107 107)⟩,⟨⟨Z758,(R (R Z5723 u107 107) u124 124),Z758,Z758⟩,(R u71 Z2012 71),Z3613,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨(R Z1098 u54 54),(R Z6255 u28 28),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2336,Z3877,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5548 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u127 Z1588 127),(R Z7610 u52 52),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2767 u113 113) u125 125),Z4662⟩,⟨⟨(R u76 Z583 76),Z5656,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1867,(R u127 (R u123 Z3256 123) 127),(R (R Z5002 u14 14) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5758 u106 106) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2064,Z3737,(R (R Z5154 u84 84) u106 106)⟩,⟨⟨(R u7 Z1146 7),(R Z6729 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2390 126),(R (R Z4150 u84 84) u106 106),Z5307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1217,(R Z6982 u28 28),Z1217,Z1217⟩,Z2482,Z4380⟩,⟨⟨(R u71 Z326 71),(R Z5584 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1723,(R Z7743 u28 28),Z1723,Z1723⟩,(R u127 Z2853 127),(R (R Z4927 u14 14) u106 106)⟩,⟨⟨Z647,Z5680,Z647,Z647⟩,Z1923,Z3417,(R (R Z5025 u14 14) u107 107)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z5798 u107 107),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,Z2145,Z3805,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5506 u91 91) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z7409 u52 52),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,Z2602,Z4483⟩,⟨⟨(R u71 Z366 71),(R Z5609 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1773,(R Z7848 u52 52),Z1773,Z1773⟩,Z2917,(R (R (R Z4964 u14 14) u91 91) u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5699 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1971,Z3531,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z1058,(R Z5848 u124 124),Z1058,Z1058⟩,(R u44 Z2256 44),Z3858,Z5250⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5532 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7581,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5632,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,Z1831,(R u62 (R u57 Z2971 57) 62),(R Z4987 u14 14)⟩,⟨⟨(R u76 Z790 76),Z5734,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u71 Z2021 71),Z3617,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨Z1105,(R Z6443 u52 52),Z1105,Z1105⟩,(R (R Z2346 u105 105) u125 125),Z3947,(R Z5287 u115 115)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5557 u107 107) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1600 u91 91),(R Z7625 u52 52),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u126 Z2800 126),(R Z4696 u115 115)⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5661 u124 124),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1871,Z3321,(R Z5006 u14 14)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5765 u106 106),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2070,Z3756,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩,⟨⟨(R u71 Z1165 71),Z6798,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2402,(R Z4180 u84 84),(R Z5423 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5469 u91 91) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1228,(R Z7105 u52 52),Z1228,Z1228⟩,(R (R Z2503 u108 108) u128 128),(R Z4404 u115 115)⟩,⟨⟨(R u71 Z330 71),Z5590,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1731,(R (R Z7768 u28 28) u52 52),Z1731,Z1731⟩,(R u127 Z2860 127),(R (R Z4932 u14 14) u115 115)⟩,⟨⟨Z682,Z5684,Z682,Z682⟩,(R Z1945 u54 54),Z3430,(R Z5032 u14 14)⟩,⟨⟨Z982,(R (R (R Z5809 u107 107) u115 115) u124 124),Z982,Z982⟩,(R u44 Z2196 44),Z3827,Z5232⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5513,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z7481 u52 52),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R (R Z2611 u113 113) u122 122),(R Z4508 u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z5613 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1813 u107 107),(R Z2926 u128 128),(R (R Z4970 u14 14) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z5705 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1975,Z3579,(R (R Z5090 u84 84) u91 91)⟩,⟨⟨Z1070,(R Z5860 u124 124),Z1070,Z1070⟩,Z2313,Z3862,(R Z5258 u106 106)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5538,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u62 Z1504 62),(R Z7589 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2740 u54 54),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u90 Z483 90),(R Z5636 u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1850,(R u62 (R u57 Z3131 57) 62),(R (R Z4992 u14 14) u106 106)⟩,⟨⟨(R u76 Z797 76),(R (R Z5745 u115 115) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2030,Z3647,(R (R Z5133 u84 84) u115 115)⟩,⟨⟨Z1121,(R Z6495 u28 28),Z1121,Z1121⟩,(R u62 Z2356 62),(R (R Z4082 u14 14) u106 106),(R Z5293 u115 115)⟩⟩,⟨⟨⟨Z294,Z5562,Z294,Z294⟩,⟨Z1649,Z7635,Z1649,Z1649⟩,(R u126 Z2809 126),(R Z4724 u124 124)⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5666 u106 106),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,Z1900,Z3339,(R (R Z5010 u14 14) u124 124)⟩,⟨⟨Z880,(R Z5770 u106 106),Z880,Z880⟩,Z2074,Z3776,(R Z5179 u84 84)⟩,⟨⟨(R u71 Z1172 71),Z6811,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2429,Z4226,(R (R Z5441 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5477 u91 91) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1233 u84 84),Z7216,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u57 Z2509 57),(R Z4430 u106 106)⟩,⟨⟨Z334,(R Z5598 u106 106),Z334,Z334⟩,⟨Z1750,(R Z7806 u52 52),Z1750,Z1750⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4953 u14 14) u91 91)⟩,⟨⟨(R Z699 u94 94),Z5689,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1952,Z3509,(R (R Z5040 u14 14) u124 124)⟩,⟨⟨Z1023,(R Z5821 u124 124),Z1023,Z1023⟩,(R u44 Z2243 44),Z3832,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5522 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1453,Z7514,Z1453,Z1453⟩,Z2632,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u1 Z402 1),(R Z5618 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1818,(R u57 Z2936 57),(R (R Z4977 u14 14) u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5713 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1987 7),Z3594,(R Z5107 u84 84)⟩,⟨⟨Z1079,Z5987,Z1079,Z1079⟩,Z2320,Z3873,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5544 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1554,(R Z7603 u52 52),Z1554,Z1554⟩,Z2749,(R Z4644 u124 124)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5650 u124 124),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1857,(R u126 Z3207 126),(R Z4996 u14 14)⟩,⟨⟨(R u76 Z803 76),(R (R Z5754 u106 106) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,Z2058,Z3712,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R Z1128 u94 94),(R Z6525 u52 52),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2377 126),(R Z4094 u14 14),Z5299⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5567 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7665 u52 52),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u126 Z2816 126),(R (R Z4913 u14 14) u84 84)⟩,⟨⟨Z629,(R (R Z5670 u106 106) u124 124),Z629,Z629⟩,Z1908,Z3355,(R (R Z5015 u14 14) u106 106)⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,Z2078,Z3783,(R (R Z5190 u84 84) u124 124)⟩,⟨⟨Z1191,(R (R Z6846 u28 28) u52 52),Z1191,Z1191⟩,(R u127 Z2441 127),(R Z4316 u91 91),(R Z5446 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5454 u91 91) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1200,(R Z6961 u28 28),Z1200,Z1200⟩,Z2463,(R Z4360 u91 91)⟩,⟨⟨(R u71 Z322 71),(R Z5575 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7716 u52 52),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2831,(R Z4923 u14 14)⟩,⟨⟨Z641,(R Z5676 u107 107),Z641,Z641⟩,Z1920,Z3385,(R (R Z5022 u14 14) u107 107)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5794 u107 107) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u57 Z2086 57),Z3792,(R Z5219 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5497 u91 91) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1328 90),(R Z7285 u52 52),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R Z2585 u54 54),(R Z4474 u106 106)⟩,⟨⟨(R u71 Z362 71),Z5604,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1763 u106 106),(R Z7825 u52 52),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2907,(R (R Z4958 u14 14) u91 91)⟩,⟨⟨Z705,Z5695,Z705,Z705⟩,Z1966,Z3522,(R (R Z5052 u14 14) u124 124)⟩,⟨⟨Z1051,(R Z5835 u124 124),Z1051,Z1051⟩,(R u44 Z2250 44),Z3840,Z5247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5528,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1470,Z7567,Z1470,Z1470⟩,(R (R Z2713 u115 115) u124 124),(R Z4566 u106 106)⟩,⟨⟨Z440,Z5625,Z440,Z440⟩,Z1825,(R (R u57 Z2948 57) u59 59),(R Z4983 u14 14)⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5725,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,(R u71 Z2016 71),Z3614,(R (R Z5118 u84 84) u107 107)⟩,⟨⟨(R Z1100 u54 54),Z6405,(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R (R Z2342 u105 105) u125 125),Z3878,(R (R Z5283 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5549 u106 106) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u127 Z1589 127),Z7612,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2769 u125 125),(R Z4666 u124 124)⟩,⟨⟨(R u76 Z584 76),Z5657,(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1868 u108 108),(R u127 Z3257 127),(R (R Z5003 u14 14) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2067,Z3738,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩,⟨⟨(R u7 Z1149 7),(R Z6746 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2394 126),(R Z4162 u84 84),(R Z5308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5465 u91 91) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1222,(R Z6990 u52 52),Z1222,Z1222⟩,Z2484,(R Z4384 u106 106)⟩,⟨⟨(R u71 Z327 71),Z5587,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1724,(R (R Z7752 u28 28) u52 52),Z1724,Z1724⟩,Z2854,(R (R Z4928 u14 14) u107 107)⟩,⟨⟨Z649,Z5681,Z649,Z649⟩,Z1925,Z3425,(R (R Z5026 u14 14) u107 107)⟩,⟨⟨Z971,(R Z5799 u107 107),Z971,Z971⟩,(R u44 Z2147 44),Z3806,Z5227⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5509,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7421 u52 52),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2605,Z4484⟩,⟨⟨(R u71 Z367 71),(R Z5610 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1787,Z2920,(R Z4966 u14 14)⟩,⟨⟨(R u7 Z722 7),(R (R Z5700 u115 115) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1972,Z3534,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨Z1060,(R Z5850 u124 124),Z1060,Z1060⟩,(R u44 Z2259 44),Z3859,Z5251⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5534,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7582,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2718 u84 84) u124 124),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u90 Z472 90),(R Z5633 u115 115),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u44 Z1833 44),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R Z4988 u14 14)⟩,⟨⟨(R u76 Z791 76),Z5735,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u71 Z2022 71),Z3619,(R (R Z5128 u84 84) u106 106)⟩,⟨⟨Z1108,(R Z6455 u28 28),Z1108,Z1108⟩,Z2348,(R (R Z4062 u14 14) u91 91),Z5288⟩⟩,⟨⟨⟨Z287,Z5559,Z287,Z287⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7630 u52 52),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u126 Z2803 126),(R Z4700 u115 115)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5663 u106 106) u107 107),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,Z1873,Z3323,(R (R Z5007 u14 14) u115 115)⟩,⟨⟨Z864,(R (R Z5766 u106 106) u124 124),Z864,Z864⟩,Z2071,Z3757,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R u71 Z1167 71),(R Z6804 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2412,(R (R Z4184 u84 84) u124 124),(R (R Z5429 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5471 u91 91) u106 106) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1229 u84 84),(R Z7126 u52 52),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2504 u128 128),Z4408⟩,⟨⟨(R u71 Z331 71),(R Z5593 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1739,(R Z7774 u52 52),Z1739,Z1739⟩,(R u127 Z2865 127),(R Z4933 u14 14)⟩,⟨⟨Z685,(R Z5685 u124 124),Z685,Z685⟩,(R Z1948 u54 54),Z3446,(R Z5033 u14 14)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5812 u107 107) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u44 Z2198 44),Z3828,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5514,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z7491 u28 28),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,(R Z2612 u122 122),(R Z4514 u106 106)⟩,⟨⟨Z386,(R Z5614 u106 106),Z386,Z386⟩,(R (R Z1815 u107 107) u115 115),(R Z2928 u128 128),(R Z4971 u14 14)⟩,⟨⟨(R u71 Z739 71),(R (R Z5708 u106 106) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1976,Z3589,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩,⟨⟨Z1072,(R (R Z5864 u115 115) u124 124),Z1072,Z1072⟩,Z2316,Z3864,Z5261⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5540 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u62 Z1509 62),(R Z7591 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2741 u54 54),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R Z515 u12 12),(R Z5641 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1851,(R u62 Z3183 62),(R (R Z4993 u14 14) u107 107)⟩,⟨⟨Z800,(R Z5748 u124 124),Z800,Z800⟩,Z2041,Z3649,(R Z5134 u84 84)⟩,⟨⟨(R Z1124 u94 94),Z6509,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u62 Z2360 62),(R (R Z4084 u14 14) u106 106),Z5294⟩⟩,⟨⟨⟨Z295,Z5563,Z295,Z295⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7641 u52 52),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u126 Z2812 126),(R (R Z4904 u14 14) u84 84)⟩,⟨⟨Z599,(R (R Z5667 u106 106) u115 115),Z599,Z599⟩,Z1902,Z3341,(R (R (R Z5012 u14 14) u106 106) u107 107)⟩,⟨⟨(R u90 Z895 90),(R Z5771 u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,Z2075,Z3778,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R u71 Z1174 71),Z6813,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u127 Z2430 127),(R Z4245 u124 124),(R Z5443 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1234 u84 84),(R Z7238 u28 28),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u57 Z2512 57),(R Z4431 u106 106)⟩,⟨⟨(R u7 Z335 7),(R Z5599 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1754,(R Z7810 u52 52),Z1754,Z1754⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4954 u14 14) u91 91)⟩,⟨⟨(R Z701 u94 94),Z5690,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1955,Z3512,(R Z5043 u14 14)⟩,⟨⟨Z1032,(R Z5826 u124 124),Z1032,Z1032⟩,(R u44 Z2244 44),Z3833,Z5239⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5523 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1455,(R Z7520 u52 52),Z1455,Z1455⟩,(R (R Z2634 u52 52) u59 59),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u65 Z415 65),(R Z5619 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1819,(R u57 Z2942 57),(R Z4979 u14 14)⟩,⟨⟨(R u71 Z746 71),(R Z5714 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1995 7),Z3596,(R Z5108 u84 84)⟩,⟨⟨Z1082,(R Z6023 u52 52),Z1082,Z1082⟩,Z2323,Z3874,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5545 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1559,Z7605,Z1559,Z1559⟩,Z2755,Z4650⟩,⟨⟨(R u76 Z574 76),(R Z5653 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1863,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z4997 u14 14) u115 115)⟩,⟨⟨Z804,(R (R Z5755 u106 106) u107 107),Z804,Z804⟩,Z2059,Z3713,(R (R (R Z5148 u84 84) u106 106) u107 107)⟩,⟨⟨(R u7 Z1135 7),(R Z6527 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2382 126),(R (R Z4114 u14 14) u124 124),(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5568,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1663 1),(R Z7680 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2818 126),(R (R Z4917 u14 14) u84 84)⟩,⟨⟨Z631,(R Z5672 u107 107),Z631,Z631⟩,Z1909,Z3373,(R (R (R Z5016 u14 14) u106 106) u115 115)⟩,⟨⟨(R u90 Z908 90),(R Z5783 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,Z2079,Z3784,(R Z5208 u91 91)⟩,⟨⟨Z1193,(R Z6861 u52 52),Z1193,Z1193⟩,(R Z2449 u107 107),(R (R Z4330 u91 91) u106 106),(R Z5447 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5456 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1210,(R Z6969 u52 52),Z1210,Z1210⟩,(R u44 Z2467 44),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R u71 Z324 71),(R (R Z5579 u115 115) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1712,(R Z7721 u52 52),Z1712,Z1712⟩,Z2832,(R Z4924 u14 14)⟩,⟨⟨Z644,(R Z5677 u107 107),Z644,Z644⟩,Z1921,Z3386,(R (R Z5023 u14 14) u107 107)⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5796 u107 107),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,(R u57 Z2089 57),Z3801,(R (R Z5220 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5501 u91 91) u115 115) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z7375 u52 52),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,(R (R Z2586 u52 52) u54 54),(R Z4478 u107 107)⟩,⟨⟨(R u71 Z363 71),(R Z5606 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1764 u106 106),(R Z7835 u52 52),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2914,(R (R Z4960 u14 14) u91 91)⟩,⟨⟨(R u7 Z710 7),(R Z5696 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1968,Z3527,(R (R Z5054 u14 14) u124 124)⟩,⟨⟨Z1054,(R Z5841 u124 124),Z1054,Z1054⟩,(R u44 Z2253 44),Z3841,(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5529,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1472,(R Z7568 u28 28),Z1472,Z1472⟩,(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R Z4570 u106 106) u115 115)⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z5626,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,(R u44 Z1827 44),(R u62 (R u57 Z2966 57) 62),(R Z4985 u14 14)⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5728,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,(R u71 Z2018 71),Z3615,(R Z5119 u84 84)⟩,⟨⟨(R Z1102 u54 54),Z6407,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R (R Z2344 u105 105) u125 125),Z3879,Z5285⟩⟩,⟨⟨⟨Z247,(R Z5552 u107 107),Z247,Z247⟩,⟨(R u127 Z1594 127),Z7613,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2770 u113 113) u125 125),(R Z4668 u124 124)⟩,⟨⟨(R u76 Z586 76),Z5659,(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1869 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5004 u14 14)⟩,⟨⟨(R u65 Z843 65),(R Z5761 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2068,Z3739,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R u71 Z1158 71),Z6753,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2396 u106 106),(R (R Z4172 u84 84) u115 115),(R Z5310 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5466 u91 91) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1223,(R (R Z6999 u28 28) u52 52),Z1223,Z1223⟩,Z2495,Z4394⟩,⟨⟨(R u71 Z328 71),(R Z5588 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1726,(R (R Z7757 u28 28) u52 52),Z1726,Z1726⟩,Z2855,(R Z4929 u14 14)⟩,⟨⟨Z651,(R Z5682 u115 115),Z651,Z651⟩,Z1928,Z3427,(R (R (R Z5027 u14 14) u107 107) u124 124)⟩,⟨⟨Z973,(R (R Z5800 u107 107) u124 124),Z973,Z973⟩,Z2161,Z3823,Z5228⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R Z7442 u52 52),Z1353,Z1353⟩,(R (R Z2607 u113 113) u122 122),Z4486⟩,⟨⟨(R u71 Z368 71),(R Z5611 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1788,Z2923,(R Z4967 u14 14)⟩,⟨⟨(R u7 Z723 7),Z5702,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1973,Z3572,(R Z5069 u84 84)⟩,⟨⟨Z1064,(R (R Z5855 u115 115) u124 124),Z1064,Z1064⟩,Z2295,Z3860,Z5254⟩⟩,⟨⟨⟨Z141,Z5535,Z141,Z141⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7586 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2719,(R Z4594 u107 107)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5634,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,(R u44 Z1836 44),(R u62 (R u57 Z3129 57) 62),(R (R Z4989 u14 14) u124 124)⟩,⟨⟨(R u76 Z795 76),(R Z5736 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u71 Z2023 71),Z3620,(R Z5130 u84 84)⟩,⟨⟨Z1109,Z6469,Z1109,Z1109⟩,(R u62 Z2351 62),(R Z4068 u14 14),Z5289⟩⟩,⟨⟨⟨Z291,Z5560,Z291,Z291⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7632 u52 52),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u126 Z2806 126),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5664 u106 106),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1876,Z3333,(R Z5008 u14 14)⟩,⟨⟨Z868,(R Z5768 u106 106),Z868,Z868⟩,Z2072,Z3763,(R Z5174 u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6807,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2423,Z4200,(R Z5432 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5474 u91 91) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1230 u84 84),(R Z7150 u52 52),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R (R Z2505 u108 108) u128 128),Z4412⟩,⟨⟨(R u71 Z332 71),Z5594,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1741,Z7797,Z1741,Z1741⟩,(R u127 Z2866 127),(R Z4934 u14 14)⟩,⟨⟨Z687,Z5687,Z687,Z687⟩,(R Z1949 u54 54),Z3469,(R (R Z5034 u14 14) u124 124)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5814 u107 107) u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2204,Z3829,Z5235⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5519 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z7493,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,Z2625,Z4526⟩,⟨⟨(R u1 Z389 1),(R (R Z5615 u106 106) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1816 u107 107) u115 115),(R Z2930 u128 128),(R Z4975 u14 14)⟩,⟨⟨(R u71 Z740 71),(R Z5709 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1984 7),Z3591,(R Z5103 u84 84)⟩,⟨⟨Z1074,(R (R Z5866 u115 115) u124 124),Z1074,Z1074⟩,Z2318,Z3866,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5542 u106 106) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 Z1515 62),(R Z7592 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2743 u54 54),Z4622⟩,⟨⟨Z519,(R (R Z5645 u115 115) u124 124),Z519,Z519⟩,Z1854,(R u62 Z3193 62),(R Z4994 u14 14)⟩,⟨⟨(R u76 Z801 76),(R Z5750 u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,Z2044,Z3675,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨(R Z1126 u94 94),Z6513,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u62 Z2362 62),(R (R Z4086 u14 14) u107 107),Z5295⟩⟩,⟨⟨⟨Z296,(R Z5564 u124 124),Z296,Z296⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7647 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u126 Z2813 126),(R (R (R Z4911 u14 14) u84 84) u106 106)⟩,⟨⟨Z625,(R Z5668 u106 106),Z625,Z625⟩,Z1903,Z3352,(R (R Z5013 u14 14) u106 106)⟩,⟨⟨Z897,(R (R Z5772 u106 106) u124 124),Z897,Z897⟩,Z2076,Z3780,(R (R (R Z5185 u84 84) u115 115) u124 124)⟩,⟨⟨Z1177,(R Z6816 u52 52),Z1177,Z1177⟩,(R u127 Z2435 127),(R Z4246 u124 124),(R (R Z5444 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5485 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),(R Z7246 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2518 57),(R Z4434 u107 107)⟩,⟨⟨(R u7 Z336 7),Z5600,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1759 u106 106),(R Z7815 u52 52),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4955 u14 14) u91 91)⟩,⟨⟨(R Z702 u94 94),(R Z5691 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1959,Z3515,(R (R Z5045 u14 14) u124 124)⟩,⟨⟨Z1044,(R Z5829 u115 115),Z1044,Z1044⟩,(R u44 Z2245 44),Z3835,Z5240⟩⟩,⟨⟨⟨Z88,Z5524,Z88,Z88⟩,⟨Z1461,(R Z7523 u28 28),Z1461,Z1461⟩,(R (R Z2635 u52 52) u59 59),(R Z4558 u106 106)⟩,⟨⟨(R u65 Z418 65),(R Z5621 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u44 Z1820 44),(R u57 Z2944 57),(R Z4980 u14 14)⟩,⟨⟨(R u71 Z748 71),(R (R Z5715 u106 106) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2007 71),Z3610,(R Z5111 u84 84)⟩,⟨⟨Z1084,Z6057,Z1084,Z1084⟩,Z2325,Z3875,(R Z5274 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5546 u106 106) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1579 u63 63),Z7606,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2761,(R Z4654 u115 115)⟩,⟨⟨(R u76 Z578 76),(R Z5654 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1865 u108 108),(R u127 (R u123 Z3254 123) 127),(R Z4999 u14 14)⟩,⟨⟨Z808,(R (R (R Z5756 u106 106) u107 107) u115 115),Z808,Z808⟩,Z2061,Z3733,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨(R u7 Z1141 7),(R Z6647 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2384 126),(R (R Z4116 u14 14) u124 124),(R Z5304 u115 115)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5569,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1689 65),(R Z7688 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2821,(R (R Z4918 u14 14) u84 84)⟩,⟨⟨Z632,(R Z5673 u107 107),Z632,Z632⟩,Z1911,Z3375,(R (R Z5017 u14 14) u106 106)⟩,⟨⟨(R u90 Z910 90),(R (R Z5784 u106 106) u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,Z2080,Z3786,(R Z5209 u91 91)⟩,⟨⟨Z1195,(R Z6867 u52 52),Z1195,Z1195⟩,Z2454,(R Z4342 u91 91),(R Z5448 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18237 ok18237)
