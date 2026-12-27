import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25726 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060389932) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 9371972912422530613306) (lf 12282290339) (lf 12282290339)) (node (lf 56629748359235) (lf 8781316788803793485836) (lf 56629748359235) (lf 56629748359235)) (lf 2023651)) (node (node (lf 106507) (lf 123157785346106) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 1080990361923141704) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 7231916391796985692180) (lf 16040845519) (lf 16040845519)) (lf 3211529)) (node (node (lf 14161191059) (lf 139654620758136) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 8855464095949909688410) (lf 30239992635415) (lf 30239992635415)) (node (lf 105785658223678075989245982) (lf 7231916398394055458848) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3350935)) (node (node (lf 6375858207) (lf 8855464075059188760628) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117047) (lf 828744803935240200) (lf 140200686117047) (lf 140200686117047)) (lf 136355549855972) (lf 3539307))) (node (node (node (lf 1597573) (lf 1117004867103031372) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 9371900858127027437632) (lf 12416491657) (lf 12416491657)) (node (lf 180324806459400) (lf 828753600296828940) (lf 180324806459400) (lf 180324806459400)) (lf 8523800679)) (node (node (lf 918828891648401546) (lf 13690830920) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 8855464088253328293964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 8781559987581718446100) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 12147925125) (lf 8486457131592242069548) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 9371999957110039068772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23623114784) (lf 999900283352629284) (lf 23623114784) (lf 23623114784)) (lf 3424585)) (node (node (lf 1297089471455674384) (lf 9150449851752004452406) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 175926223028272) (lf 8191075019440519381000) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 3539315))) (node (node (node (lf 1409392645) (lf 1035951068658057312) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 1008918473160097864) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 6272568606372032331796) (lf 129207314768067) (lf 129207314768067)) (lf 2040055)) (node (node (lf 1302667) (lf 126458065109076) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 9371954912317672259668) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916741) (lf 8191093041535610290198) (lf 14295916741) (lf 14295916741)) (lf 3244321)) (node (node (lf 1319063) (lf 8412580087702768582708) (lf 1319063) (lf 1319063)) (node (lf 34638576050203) (lf 999903578733396030) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 8781541983078813581350) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 12013854883) (lf 1144014369366655030) (lf 12013854883) (lf 12013854883)) (node (lf 6644392003) (lf 828759097586614280) (lf 6644392003) (lf 6644392003)) (lf 140203907735759) (lf 3506557))) (node (node (node (lf 188423) (lf 119858847760436) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 139646433149000) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 8781370836397368541204) (lf 1695823) (lf 1695823)) (lf 140203706269886)) (node (node (lf 3288604689) (lf 139652607492186) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1026940568519524438) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 8781532967083465801750) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309873)) (node (node (lf 120409073868947) (lf 9371900851529957670964) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581229) (lf 5682263782215928414216) (lf 1581229) (lf 1581229)) (node (lf 13208400242012121219110) (lf 999903583229689918) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)) (node (node (lf 125906229436579) (lf 954865381221662778) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 7453367386077380771848) (lf 55531042086981) (lf 55531042086981)) (lf 202317723713584) (lf 12483387450)))) (node (node (node (node (lf 548871) (lf 1116991672963498036) (lf 548871) (lf 548871)) (node (lf 15503646887) (lf 918839882200711232) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 828744804203675660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859763)) (node (node (lf 1155211) (lf 12885491776) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1117021358502264904) (lf 7449468967) (lf 7449468967)) (node (lf 16175079629) (lf 855785094202769428) (lf 16175079629) (lf 16175079629)) (lf 3178765)) (node (node (lf 12013756563) (lf 7822257251347178405932) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8855464099248444571744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862815) (lf 999900283084193824) (lf 140202833862815) (lf 140202833862815)) (lf 3473729)) (node (node (lf 14966595743) (lf 9150639001836842729524) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866543) (lf 8781325793804024987656) (lf 140200551866543) (lf 140200551866543)) (lf 1630363545429098538) (lf 3285391))) (node (node (node (lf 1204363) (lf 119855827861590) (lf 1204363) (lf 1204363)) (node (lf 1515697) (lf 8412724209487914467392) (lf 1515697) (lf 1515697)) (node (lf 58829979639883) (lf 7305703363693911605260) (lf 58829979639883) (lf 58829979639883)) (lf 7986798647)) (node (node (lf 647185) (lf 15033172040) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 9150639015030982262860) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151171) (lf 8191048005539336503318) (lf 5839151171) (lf 5839151171)) (lf 3211543)) (node (node (lf 954862087049461892) (lf 1080958476085805100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 9150639029324633423974) (lf 12416639157) (lf 12416639157)) (node (lf 1843361) (lf 828759099599880230) (lf 1843361) (lf 1843361)) (lf 3195211)) (node (node (lf 12953329809) (lf 1144014369366540342) (lf 12953329809) (lf 12953329809)) (node (lf 12953575601) (lf 828752500516749320) (lf 12953575601) (lf 12953575601)) (lf 69826572574823) (lf 3424633))) (node (node (node (lf 4630683653) (lf 1117019160485757030) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715875) (lf 1117004865827602504) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 7453160227091591118868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69826438225983)) (node (node (lf 1433735) (lf 14630469718) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 9150611997831264501844) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 828755799991205910) (lf 47834326425623) (lf 47834326425623)) (lf 3211559)) (node (node (lf 1220745) (lf 98961818452020) (lf 1220745) (lf 1220745)) (node (lf 12819325099) (lf 5682227753418909384712) (lf 12819325099) (lf 12819325099)) (node (lf 1876069) (lf 999900283755282474) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 8338730055520019054755) (lf 8486529194683838267446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 8191147077034557440008) (lf 15235326147) (lf 15235326147)) (lf 140203773485263) (lf 3408255))) (node (node (node (lf 1237127) (lf 102266795671606) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1144034160575987784) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7231862348601457147924) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 1187977) (lf 139653010145376) (lf 1187977) (lf 1187977)) (node (lf 6863008549520194945170) (lf 1026943867054456918) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610245001371) (lf 882806692369694746) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 981886983751221386) (lf 1080962874132316212) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244535) (lf 6493920521460625080328) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 999906881764573252) (lf 16040911015) (lf 16040911015)) (lf 3457381)) (node (node (lf 15369412773) (lf 1116994970222919738) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 5682263784414951669772) (lf 125907840311491) (lf 125907840311491)) (lf 16175194289) (lf 13691314252)))) (node (node (node (node (lf 286739) (lf 1116998268757737479) (lf 286739) (lf 286739)) (node (lf 1368229) (lf 1144019866924679232) (lf 1368229) (lf 1368229)) (node (lf 1035941177349128326) (lf 6051252709085342334988) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958565)) (node (node (lf 1155085) (lf 119859653066816) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1144050653250650184) (lf 12819243183) (lf 12819243183)) (node (lf 131956429406412) (lf 1071957876316946452) (lf 131956429406412) (lf 131956429406412)) (lf 3293453)) (node (node (lf 46732801122323) (lf 918828887084433452) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841255) (lf 9150666047623862812768) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926708908190) (lf 8781532972581023940640) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973)) (node (node (lf 12819095703) (lf 7822257256844736544822) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 6051252706886319079432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407411962027) (lf 3408241))) (node (node (node (lf 1597587) (lf 136348770959446) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8634103152771341254720) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 909828289194442764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17114783975)) (node (node (lf 647199) (lf 16107044936) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 1080980466318360660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 7010483406417541988374) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 10256777044239291965446) (lf 8855464070661142249516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 9372063010803357253738) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 891813892429758502) (lf 7181492323) (lf 7181492323)) (lf 3342667)) (node (node (lf 1335331) (lf 954863182332723254) (lf 1335331) (lf 1335331)) (node (lf 12953460897) (lf 828753600028393480) (lf 12953460897) (lf 12953460897)) (lf 61030076833839) (lf 3539321))) (node (node (node (lf 11074117765) (lf 1144050654123114616) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 1080980466318344264) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 182524098199620) (lf 7305604288900155785236) (lf 182524098199620) (lf 182524098199620)) (lf 1720444884026638398)) (node (node (lf 1695919) (lf 16107044950) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 9150621005030519259220) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 7305703369191469744150) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326247)) (node (node (lf 828750302433935496) (lf 9150503893848021368884) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276715) (lf 6272523563778688778248) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603345245796859940) (lf 891813893100847152) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3473755)) (node (node (lf 29140078338053) (lf 9371972910223507357750) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161633475) (lf 891813890416492552) (lf 14161633475) (lf 14161633475)) (lf 9372026984762366017742) (lf 112159246352395))) (node (node (node (lf 1188959098322862084) (lf 119858981978166) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879686285) (lf 1117015860944044104) (lf 11879686285) (lf 11879686285)) (node (lf 1695943) (lf 7231871355800711905300) (lf 1695943) (lf 1695943)) (lf 3285391)) (node (node (lf 1204243) (lf 136354743648356) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 1080989262411497558) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410617757850) (lf 828752502127362080) (lf 120410617757850) (lf 120410617757850)) (lf 3424567)) (node (node (lf 2214846487) (lf 8412697181293080428596) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 8191020976244990836744) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 1071965575314260038) (lf 1892581) (lf 1892581)) (lf 3408231)) (node (node (lf 1368103) (lf 8412670162993851039802) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 6272559594774731063308) (lf 125907840311429) (lf 125907840311429)) (lf 958547) (lf 15301640203)))) (node (node (node (node (lf 1106053) (lf 123154631229512) (lf 1106053) (lf 1106053)) (node (lf 1368201) (lf 8486457142587358347328) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 7231844329804901122060) (lf 40136939708425) (lf 40136939708425)) (lf 8523817079)) (node (node (lf 81000834017446539126980612) (lf 128655746220096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9371900864724097204300) (lf 16040452267) (lf 16040452267)) (node (lf 131956429406352) (lf 8781532965983954173972) (lf 131956429406352) (lf 131956429406352)) (lf 3244303)) (node (node (lf 10182981059645083369476) (lf 1116987273641525292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322647) (lf 9150621013826612281444) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144036915530023070) (lf 828755800930730020) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260743)) (node (node (lf 1318945) (lf 864791188845625398) (lf 1318945) (lf 1318945)) (node (lf 9371810785588483047582) (lf 828750301493461000) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 130857656139946) (lf 3359091))) (node (node (node (lf 872488965) (lf 1117012563684425818) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 9371981922920320254016) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 7305766414088694906892) (lf 129206375243971) (lf 129206375243971)) (lf 206716307161204)) (node (node (lf 1187975) (lf 14227783764) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 8486484175180238897236) (lf 12953460911) (lf 12953460911)) (node (lf 1531287650685304900) (lf 6125057705276382412822) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3277083)) (node (node (lf 12282224791) (lf 9372062976718496792620) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 855777395541000234) (lf 1581241) (lf 1581241)) (node (lf 15369789635) (lf 7231979452087373643814) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 11476967587) (lf 9371900852629469298742) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8191102041038283653128) (lf 5033730115) (lf 5033730115)) (lf 140203907735787) (lf 3391869))) (node (node (node (lf 13221798021) (lf 128654404042796) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 125351037157448) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 828750302298767380) (lf 13758980237) (lf 13758980237)) (lf 140203773386943)) (node (node (lf 2214731789) (lf 125358956118106) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 9371999948313946046548) (lf 12550840499) (lf 12550840499)) (node (lf 2040033) (lf 1071957876451164182) (lf 2040033) (lf 2040033)) (lf 3457325)) (node (node (lf 10404368998033136959498) (lf 8412670159695316156468) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581243) (lf 7453115184498247565320) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 7305793455477668479024) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 11611185315) (lf 7822284280641524072506) (lf 11611185315) (lf 11611185315)) (node (lf 46734143692867) (lf 7231979435594699227144) (lf 46734143692867) (lf 46734143692867)) (lf 9372022478413690945710) (lf 11543863340))) (node (node (node (lf 1188989885118226438) (lf 139650191573046) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3288719403) (lf 1080989262411497544) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 6494019607249497178132) (lf 14966972619) (lf 14966972619)) (lf 3449251)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (node (lf 12416622741) (lf 1117024657037197398) (lf 12416622741) (lf 12416622741)) (node (lf 69825498701915) (lf 828753601639006240) (lf 69825498701915) (lf 69825498701915)) (lf 3473723)) (node (node (lf 4228112411) (lf 8486511179185817124916) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 6051207670890045292552) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16712081637) (lf 8781541996272953114686) (lf 16712081637) (lf 16712081637)) (lf 3359083)) (node (node (lf 10846928735012479320070) (lf 9150566947541339553850) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 7231790286609372577804) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811091) (lf 16644104312))))) (node (node (node (node (node (lf 155653) (lf 1053936879865249836) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 9371981919621785370682) (lf 15503515811) (lf 15503515811)) (node (lf 47834058006599) (lf 5903633720499123699724) (lf 47834058006599) (lf 47834058006599)) (lf 2023635)) (node (node (lf 221195) (lf 126456320278586) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1117019159478976584) (lf 4228243499) (lf 4228243499)) (node (lf 15101190349) (lf 7305703368091958116372) (lf 15101190349) (lf 15101190349)) (lf 3227913)) (node (node (lf 10403111059) (lf 810742495758942252) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 9150612001129799385178) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 7305703374689027883040) (lf 123710025195727) (lf 123710025195727)) (lf 3375425)) (node (node (lf 10805829787) (lf 9150611980239078457396) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 7231799291609604079624) (lf 140200686117039) (lf 140200686117039)) (lf 1925227) (lf 3162479))) (node (node (node (lf 1204359) (lf 116557292945492) (lf 1204359) (lf 1204359)) (node (lf 1515685) (lf 981890277923536960) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 7305658327697637818380) (lf 1663051) (lf 1663051)) (lf 8523800663)) (node (node (lf 918828891447050372) (lf 14227767368) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 9150611993433217990732) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 5903651740395191353366) (lf 5704933443) (lf 5704933443)) (lf 3195157)) (node (node (lf 14295408773) (lf 8855392013067104190508) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 9150666049822886068324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1071957877390688292) (lf 1843423) (lf 1843423)) (lf 3457353)) (node (node (lf 10625756967207516225552) (lf 918834384642572342) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926223028256) (lf 8781370829800298774536) (lf 175926223028256) (lf 175926223028256)) (lf 62129856929895) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1117015861950873696) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1035940071326974024) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 6493929535256949604372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2039993)) (node (node (lf 1433739) (lf 131955623329876) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 8486529211176512684116) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 828753600967917590) (lf 117112149942421) (lf 117112149942421)) (lf 3277089)) (node (node (lf 1237129) (lf 9150449850652492824628) (lf 1237129) (lf 1237129)) (node (lf 1414164371814629418) (lf 1071961172771455038) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442819) (lf 828759099868315690) (lf 15772442819) (lf 15772442819)) (lf 3359063)) (node (node (lf 15235080355) (lf 9150566945342316298294) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 7010555456314998652936) (lf 13356277955) (lf 13356277955)) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 319495) (lf 126455917625396) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 1008926169741606984) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 6125057704176870785044) (lf 5302214727) (lf 5302214727)) (lf 1148553160883421374)) (node (node (lf 9731940489) (lf 125359358771296) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1035947767908483158) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 6125039693076896153626) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375413)) (node (node (lf 837756402512576650) (lf 981883680853770292) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1482925) (lf 5903624711100845686792) (lf 1482925) (lf 1482925)) (node (lf 13208400238163494748198) (lf 1071961177267748926) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461)) (node (node (lf 11611185285) (lf 102260353335354) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 8191237149027105013768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 24696987696) (lf 12885426187)))) (node (node (node (node (lf 155659) (lf 100064886964278) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 105558888218688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 7305586270103599759372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1728691)) (node (node (lf 1269899) (lf 112163071557696) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1144042956669141064) (lf 7449600047) (lf 7449600047)) (node (lf 15101173905) (lf 882806691967041556) (lf 15101173905) (lf 15101173905)) (lf 3195149)) (node (node (lf 14161240211) (lf 9150422824656682041388) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 9150612004428334268512) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202699612367) (lf 7305793446681575456800) (lf 140202699612367) (lf 140202699612367)) (lf 3522881)) (node (node (lf 10671579287) (lf 9150666023434607001652) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 5903651732698609958920) (lf 140200551866527) (lf 140200551866527)) (lf 1630363545428901930) (lf 3309935))) (node (node (node (lf 1335435) (lf 123154362794070) (lf 1335435) (lf 1335435)) (node (lf 1450121) (lf 8486511185782886891584) (lf 1450121) (lf 1450121)) (node (lf 99739700883462732043010058) (lf 855785093665898508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575)) (node (node (lf 253963) (lf 15301640264) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 981901273039814740) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 6051252714582900473878) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 1237015) (lf 1116987273641639980) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 9150666050922397696102) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 7305703377987562766374) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 15101075617) (lf 7822338321638029361206) (lf 15101075617) (lf 15101075617)) (node (lf 12953575585) (lf 7010501413119470108680) (lf 12953575585) (lf 12953575585)) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1117019160754192486) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 1008922871206674504) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 8781325800401094754324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1720444884563640414)) (node (node (lf 1695879) (lf 15033172054) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 9371972926716181774420) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 7231889371298733047830) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 1515669) (lf 981883680853655604) (lf 1515669) (lf 1515669)) (node (lf 12819325083) (lf 5903588682303826657288) (lf 12819325083) (lf 12819325083)) (node (lf 1603345245797105732) (lf 7231979454286396899370) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3359067)) (node (node (lf 1351717) (lf 8634103147273783115830) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8781442887394336833544) (lf 13624729795) (lf 13624729795)) (lf 140203773485231) (lf 3473791))) (node (node (node (lf 1368199) (lf 105565330604086) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 1026943867054456904) (lf 11611234469) (lf 11611234469)) (node (lf 7449731143) (lf 6272640663966070390804) (lf 7449731143) (lf 7449731143)) (lf 3219847)) (node (node (lf 11879587985) (lf 126459138850916) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 1035951066443415638) (lf 1482805) (lf 1482805)) (node (lf 122060489244874) (lf 891813891624452122) (lf 122060489244874) (lf 122060489244874)) (lf 3522869)) (node (node (lf 8043618172539877081226) (lf 1116991671688151092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 828743704423596040) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577781959) (lf 1071964475802632260) (lf 16577781959) (lf 16577781959)) (lf 3506533)) (node (node (lf 15369281669) (lf 1144016568389795898) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 5903624713299868942348) (lf 125908377182403) (lf 125908377182403)) (lf 1974449) (lf 14228185172)))) (node (node (node (node (lf 548883) (lf 1116998270033264704) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 7822338327135587500096) (lf 12416589991) (lf 12416589991)) (node (lf 126457193447558) (lf 6125039685380314759180) (lf 126457193447558) (lf 126457193447558)) (lf 958549)) (node (node (lf 42334217707533) (lf 123158187999296) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040468655) (lf 8486457149184428113996) (lf 16040468655) (lf 16040468655)) (node (lf 123159128408208) (lf 7305793440084505690132) (lf 123159128408208) (lf 123159128408208)) (lf 3326221)) (node (node (lf 46732801122309) (lf 954857684640268332) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841239) (lf 9372063005305799114848) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144037465621479582) (lf 7453376406470775062560) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162439)) (node (node (lf 14966579351) (lf 8412553067204515938358) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751548590) (lf 6125039683181291503624) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 131407411765419) (lf 3441009))) (node (node (node (lf 1597603) (lf 1008926172627337306) (lf 1597603) (lf 1597603)) (node (lf 25841543503907) (lf 8855464081656258527296) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410416455883) (lf 999900281742016524) (lf 120410416455883) (lf 120410416455883)) (lf 17114783927)) (node (node (lf 647215) (lf 16643981384) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 1117009263874195540) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 7231844335302459260950) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 84023517546408279781031942) (lf 9150611975841031946284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 9372063014101892137072) (lf 16711622839) (lf 16711622839)) (node (lf 6913024067) (lf 909828290939273254) (lf 6913024067) (lf 6913024067)) (lf 3457357)) (node (node (lf 2617548835) (lf 8486457137089800208438) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 7010510420318724866056) (lf 869299194036617376) (lf 869299194036617376)) (lf 110620845065368920025317422) (lf 3187075))) (node (node (node (lf 13221601413) (lf 11543314476) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 1117009263874179144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 182524098199564) (lf 6125039689778361270292) (lf 182524098199564) (lf 182524098199564)) (lf 140204310388959)) (node (node (lf 7600842271574581133446) (lf 16643981398) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 9371981933915436531796) (lf 3557187619) (lf 3557187619)) (node (lf 16711950549) (lf 882806692101259286) (lf 16711950549) (lf 16711950549)) (lf 3162411)) (node (node (lf 1269787) (lf 954862082821095476) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 6493884492663606050824) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789637) (lf 999900284157935664) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 55528894341157) (lf 9371981917422762115126) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 909828288926007304) (lf 15235375299) (lf 15235375299)) (lf 9372026984762366017710) (lf 9060401163))) (node (node (node (lf 9740205138888510980100) (lf 125356540198966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185293) (lf 1144037459110920264) (lf 11611185293) (lf 11611185293)) (node (lf 1827023) (lf 7305658332095684329492) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1117018059967332438) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999919527894007962) (lf 7231862355198526914592) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035)) (node (node (lf 4228128799) (lf 8486484157588052852788) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 8781316786604770230280) (lf 34638576148527) (lf 34638576148527)) (node (lf 16712081639) (lf 1071978769453793374) (lf 16712081639) (lf 16712081639)) (lf 3424615)) (node (node (lf 30239724199971) (lf 9150539925943575281722) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377182341) (lf 6493920523659648335884) (lf 125908377182341) (lf 125908377182341)) (lf 974947) (lf 15435874315)))) (node (node (node (node (lf 1138821) (lf 136348770959432) (lf 1138821) (lf 1138821)) (node (lf 12416589989) (lf 8634031095177303195712) (lf 12416589989) (lf 12416589989)) (node (lf 180324806475844) (lf 7305631306099873546252) (lf 180324806475844) (lf 180324806475844)) (lf 8121147495)) (node (node (lf 774698310208405636) (lf 131954281152576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 1117004865827684428) (lf 12819226791) (lf 12819226791)) (node (lf 131956429389968) (lf 7453376399873705295892) (lf 131956429389968) (lf 131956429389968)) (lf 3260687)) (node (node (lf 12147925139) (lf 9150503889449974857772) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 9371981942711529554020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 828759099465662500) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 53330676293663) (lf 7822284278442500816950) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371806279240076607646) (lf 7010483398720960593928) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 130857655943338) (lf 3391859))) (node (node (node (lf 1409359877) (lf 1144034161448697946) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 9150639008433912496192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 5903633724897170210836) (lf 129207314784459) (lf 129207314784459)) (lf 206716307161204)) (node (node (lf 1302673) (lf 119860995244116) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 9150566961834990714964) (lf 16174686383) (lf 16174686383)) (node (lf 1531287650685304852) (lf 6493992586751244533782) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326235)) (node (node (lf 819742003734659206) (lf 819754093060210740) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 909820591069544490) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 8191210143922015158310) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 12013838499) (lf 1026920777310191670) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 8781397851398063046664) (lf 5033746499) (lf 5033746499)) (lf 132507192090831) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 131952938975276) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 126450683002952) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7305631310497920057364) (lf 112713566560397) (lf 112713566560397)) (lf 140204243271902)) (node (node (lf 3288473613) (lf 126458467762266) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9150666041026793046100) (lf 12148170915) (lf 12148170915)) (node (lf 16644833492) (lf 7231979443291280621590) (lf 16644833492) (lf 16644833492)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 8486457135990288580660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532085) (lf 8190984947447971807240) (lf 1532085) (lf 1532085)) (node (lf 61029808365607) (lf 7453376415266868084784) (lf 61029808365607) (lf 61029808365607)) (lf 3440993)) (node (node (lf 12148056227) (lf 8412580091001303466042) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 7453340364479616499720) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 12080021515))) (node (node (node (lf 9731907717) (lf 105565599039546) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 1117018059967332424) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 828755799856988180) (lf 16040714443) (lf 16040714443)) (lf 3482023)) (node (node (lf 10134659219) (lf 136355146301546) (lf 10134659219) (lf 10134659219)) (node (lf 12148056213) (lf 1144050653250650198) (lf 12148056213) (lf 12148056213)) (node (lf 69825498701911) (lf 7231871362397781671968) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 6375596059) (lf 9150593965840568942644) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117051) (lf 6124994647185017716744) (lf 140200686117051) (lf 140200686117051)) (node (lf 1974501) (lf 8781650082664010203198) (lf 1974501) (lf 1974501)) (lf 3391851)) (node (node (lf 10847144907794593103878) (lf 9150593969139103825978) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 7305577262904345001996) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 811059) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 1116987274916986924) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 9150639005135377612858) (lf 12282355879) (lf 12282355879)) (node (lf 56630151028807) (lf 6051207673089068548108) (lf 56630151028807) (lf 56630151028807)) (lf 2023603)) (node (node (lf 352267) (lf 136351925076026) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1144040757645852744) (lf 7449468971) (lf 7449468971)) (node (lf 16174932173) (lf 7453277320681902964756) (lf 16174932173) (lf 16174932173)) (lf 3260681)) (node (node (lf 12013723795) (lf 9150395803058917769260) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 9372063002007264231514) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202833862875) (lf 882806692772347936) (lf 140202833862875) (lf 140202833862875)) (lf 3408193)) (node (node (lf 10805829783) (lf 9371972909123995729972) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117023) (lf 7453160220494521352200) (lf 140200686117023) (lf 140200686117023)) (lf 61030076604459) (lf 3211631))) (node (node (node (lf 1335431) (lf 1008922873824018516) (lf 1335431) (lf 1335431)) (node (lf 1351817) (lf 1116998268757917760) (lf 1351817) (lf 1351817)) (node (lf 50033081294923) (lf 828755799320117260) (lf 50033081294923) (lf 50033081294923)) (lf 8523800631)) (node (node (lf 253969) (lf 704584) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 8634112166567665778764) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 828747003898052630) (lf 5704933395) (lf 5704933395)) (lf 3227925)) (node (node (lf 14295670933) (lf 9150539918246993887276) (lf 14295670933) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 9372026978707803340900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321377) (lf 7231979450987862016036) (lf 15101321377) (lf 15101321377)) (lf 3490121)) (node (node (lf 12953329823) (lf 1026920777310076982) (lf 12953329823) (lf 12953329823)) (node (lf 175926222913568) (lf 6272631650169745866760) (lf 175926222913568) (lf 175926222913568)) (lf 69826572574827) (lf 3375481))) (node (node (node (lf 4630618117) (lf 1144037459983581280) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1053954470104891464) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 828744804740546580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3113076)) (node (node (lf 1695883) (lf 136353669906516) (lf 1695883) (lf 1695883)) (node (lf 16174817457) (lf 8634103163766457532500) (lf 16174817457) (lf 16174817457)) (node (lf 14295802005) (lf 7231871356900223533078) (lf 14295802005) (lf 14295802005)) (lf 3309861)) (node (node (lf 1515671) (lf 918833285130944564) (lf 1515671) (lf 1515671)) (node (lf 1414164371814629402) (lf 5460866824533992112136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442787) (lf 882806693443436586) (lf 15772442787) (lf 15772442787)) (lf 3408215)) (node (node (lf 12013887651) (lf 8412724203990356328502) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 7231916385199915925512) (lf 13624713411) (lf 13624713411)) (lf 140203773485287) (lf 3359103))) (node (node (node (lf 581639) (lf 128654940913716) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 1026940568519524424) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 6493992585651732906004) (lf 6375989323) (lf 6375989323)) (lf 3162371)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1117012562409111638) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 7231844337501482516506) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 981871590588432522) (lf 1008905279020646452) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565599989932) (lf 6051198663690790535176) (lf 105565599989932) (lf 105565599989932)) (node (lf 15504007367) (lf 891820490707484740) (lf 15504007367) (lf 15504007367)) (lf 3391845)) (node (node (lf 15369347237) (lf 981886979388538938) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 8781559980984648679432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974511) (lf 1105992)))) (node (node (node (node (lf 286731) (lf 1116992772475125814) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 1026926274868215872) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 8781325796003048243212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 135255098540210)) (node (node (lf 1400971) (lf 116561118134336) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1117024657037197384) (lf 11879702699) (lf 11879702699)) (node (lf 16174915729) (lf 891813891221798932) (lf 16174915729) (lf 16174915729)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 7822284272944942678060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9150621011627589025888) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612319) (lf 7453367399271520305184) (lf 140202699612319) (lf 140202699612319)) (lf 3547567)) (node (node (lf 12819095707) (lf 9372062981116543303732) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 828747002958528520) (lf 140200551833775) (lf 140200551833775)) (lf 1630361895557480490) (lf 3342703))) (node (node (node (lf 1597579) (lf 131950455947350) (lf 1597579) (lf 1597579)) (node (lf 1515657) (lf 9150593972437638709312) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 882806691430170636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114800375)) (node (node (lf 385031) (lf 15435874376) (lf 385031) (lf 385031)) (node (lf 62125695672337) (lf 1008922871206690900) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 6125039690877872898070) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 10256632915856606773254) (lf 8265123224305089069100) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 9372063008604333998182) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 855785095410728998) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 123708011454609) (lf 8412634131997808754742) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389105) (lf 7453223270889304653832) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324327) (lf 3473785))) (node (node (node (lf 13221568645) (lf 1117021359777448042) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1026937269984591944) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 6125012668180596998164) (lf 1679437) (lf 1679437)) (lf 1720444884563640382)) (node (node (lf 1433759) (lf 15301640278) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8634112170965712289876) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 828759098526138390) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260711)) (node (node (lf 1319049) (lf 1008905279020531764) (lf 1319049) (lf 1319049)) (node (lf 12550824107) (lf 6051162634893771505672) (lf 12550824107) (lf 12550824107)) (node (lf 1603345245797105700) (lf 7305793452179133595690) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3391835)) (node (node (lf 29140078338083) (lf 8855464076158700388406) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 855785093397463048) (lf 14161600707) (lf 14161600707)) (lf 140203773452495) (lf 3506559))) (node (node (node (lf 1630343) (lf 12214403126) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1035951066443415624) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 6494001592850987663380) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 1319057) (lf 128658162139236) (lf 1319057) (lf 1319057)) (node (lf 29140480991253) (lf 1117015860944044118) (lf 29140480991253) (lf 29140480991253)) (node (lf 122060489244826) (lf 6125057710773940551712) (lf 122060489244826) (lf 122060489244826)) (lf 3359031)) (node (node (lf 1302559) (lf 1144013269855027252) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 7305577260705321746440) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870067985174806694) (lf 909835988728627270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 125906229436549) (lf 7822338323837052616762) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 6051198665889813790732) (lf 125908377247941) (lf 125908377247941)) (lf 974965) (lf 14228217940)))) (node (node (node (node (lf 548899) (lf 5771952135) (lf 548899) (lf 548899)) (node (lf 1450151) (lf 9150503900445091135552) (lf 1450151) (lf 1450151)) (node (lf 126457663250566) (lf 6493974566855176880140) (lf 126457663250566) (lf 126457663250566)) (lf 958517)) (node (node (lf 9887652990688889487364) (lf 125357211287616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 8855392030659290234956) (lf 11745452199) (lf 11745452199)) (node (lf 131955221430416) (lf 7453367392674450538516) (lf 131955221430416) (lf 131955221430416)) (lf 3162383)) (node (node (lf 1243022085866012676) (lf 94563771940908) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 100617327796375) (lf 8634112179761805312100) (lf 100617327796375) (lf 100617327796375)) (node (lf 9371954918371161129118) (lf 828753601907441700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211591)) (node (node (lf 14966841503) (lf 8486340043499488362550) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751548574) (lf 6272613635771236352008) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 129207851638955) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 1035947770123173978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 9150611986836148224064) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509478091) (lf 1071957875780075532) (lf 129206509478091) (lf 129206509478091)) (lf 16577781943)) (node (node (lf 81605370723245044590002182) (lf 17046683720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 1144030862041071700) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 981901281160872082) (lf 7305631311597431685142) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195163)) (node (node (lf 10671546515) (lf 9150638997438796218412) (lf 10671546515) (lf 10671546515)) (node (lf 1515701) (lf 891794097932124180) (lf 1515701) (lf 1515701)) (node (lf 6913024035) (lf 999900283486847014) (lf 6913024035) (lf 6913024035)) (lf 3490125)) (node (node (lf 2885984291) (lf 8855392018564662329398) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 7231871349203642138632) (lf 1597507) (lf 1597507)) (lf 110621361578709332299202606) (lf 3219847))) (node (node (node (lf 11074183301) (lf 119858310889516) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 119852807929928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 182524098150412) (lf 6272613642368306118676) (lf 182524098150412) (lf 182524098150412)) (lf 140204310388927)) (node (node (lf 1187857) (lf 17046683734) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 8855491114249139077204) (lf 3959873587) (lf 3959873587)) (node (lf 1843413) (lf 891813891356016662) (lf 1843413) (lf 1843413)) (lf 3195179)) (node (node (lf 50031738740763) (lf 8043735278220454035508) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 828739306377019400) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369543845) (lf 1071957878195994672) (lf 15369543845) (lf 15369543845)) (lf 3342687)) (node (node (lf 55528894275589) (lf 9372062982216054931510) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 999900281473581064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8855513644349823500462) (lf 123154362793995))) (node (node (node (lf 9740205138888510980100) (lf 128655075131446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1035953265466703944) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1958095) (lf 7453232284685629177876) (lf 1958095) (lf 1958095)) (lf 3318163)) (node (node (lf 1812111379) (lf 128658296356966) (lf 1812111379) (lf 1812111379)) (node (lf 12148170917) (lf 1144039658134208598) (lf 12148170917) (lf 12148170917)) (node (lf 1826911) (lf 7305649331493499338784) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 6375612447) (lf 9371927873127721943092) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 5682272789415183171592) (lf 69823216705591) (lf 69823216705591)) (node (lf 1974503) (lf 8781532989073698357310) (lf 1974503) (lf 1974503)) (lf 3457383)) (node (node (lf 56628540137507) (lf 9371900854828492554298) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276964839618) (lf 828743704692031500) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 974931) (lf 16107044875)))) (node (node (node (node (lf 1204357) (lf 1008918476045942860) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 8855392024062220468288) (lf 11879620745) (lf 11879620745)) (node (lf 1477220814650114056) (lf 7453205258689818394636) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8121147479)) (node (node (lf 918813498284261508) (lf 136352327729216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 1144026463994560588) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8191246162823429537812) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 14295408787) (lf 8043735273822407524396) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8855491123045232099428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 23623114846) (lf 7305703376888051138596) (lf 23623114846) (lf 23623114846)) (lf 3342663)) (node (node (lf 53330676293649) (lf 8412580088802280210486) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581121) (lf 7231844327605877866504) (lf 1581121) (lf 1581121)) (lf 129207784521898) (lf 3473779))) (node (node (node (lf 2483101701) (lf 1026943867054456839) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 9372062987713613070400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 6051207677487115059220) (lf 129206509461699) (lf 129206509461699)) (lf 206716307161204)) (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 8412724220483030745172) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308434414017740820) (lf 828752501456273430) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785)) (node (node (lf 10134659209) (lf 9150404814656219037748) (lf 10134659209) (lf 10134659209)) (node (lf 2039993) (lf 1071950177655177258) (lf 2039993) (lf 2039993)) (node (lf 15772475619) (lf 7305793449980110340134) (lf 15772475619) (lf 15772475619)) (lf 3473749)) (node (node (lf 15235063971) (lf 1080963973643943990) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 828755799051681800) (lf 5570617411) (lf 5570617411)) (lf 132507192090799) (lf 3441021))) (node (node (node (lf 1105927) (lf 136350985551916) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 131948912230472) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758931085) (lf 7453205263087864905748) (lf 13758931085) (lf 13758931085)) (lf 140204243271870)) (node (node (lf 2214731785) (lf 131956025983066) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 9372026969911710318676) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 7305766419586253045782) (lf 1794139) (lf 1794139)) (lf 3211569)) (node (node (lf 120407194820755) (lf 8855392017465150701620) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532077) (lf 8781280757807751200776) (lf 1532077) (lf 1532077)) (node (lf 61029808136231) (lf 882809992917844030) (lf 61029808136231) (lf 61029808136231)) (lf 3473761)) (node (node (lf 15369281699) (lf 8486367067296275890234) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 8191210127429340741640) (lf 55530505183301) (lf 55530505183301)) (lf 24696987758) (lf 12214951990))) (node (node (node (lf 1122437) (lf 12482838586) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 1144039658134208584) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7231889370199221420052) (lf 14966972615) (lf 14966972615)) (lf 3383707)) (node (node (lf 10403094675) (lf 139653681234026) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 8486511200076538052698) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364451415) (lf 7305658338692754096160) (lf 69825364451415) (lf 69825364451415)) (lf 3244351)) (node (node (lf 4228112407) (lf 9371954894725486215220) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 6272568599774962565128) (lf 106115691372719) (lf 106115691372719)) (node (lf 2040037) (lf 8781541999571487998020) (lf 2040037) (lf 2040037)) (lf 3441003)) (node (node (lf 10847144912193109417990) (lf 8855464078357723643962) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964839556) (lf 7453151215494289850380) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 679987) (lf 16644137080))))) (node (node (node (node (node (lf 548869) (lf 1008905281637974068) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 9372062984415078187066) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 6124994649384040972300) (lf 56630687899719) (lf 56630687899719)) (lf 1859795)) (node (node (lf 614411) (lf 139650460008506) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 1080992560946430024) (lf 4228243495) (lf 4228243495)) (node (lf 16175079631) (lf 8781442893991406600212) (lf 16175079631) (lf 16175079631)) (lf 3293449)) (node (node (lf 14161207443) (lf 9150404810258172526636) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 8486529217773582450784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862863) (lf 891813892027105312) (lf 140202833862863) (lf 140202833862863)) (lf 3440961)) (node (node (lf 12819112095) (lf 8855473082258443518004) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866551) (lf 8191029983444245594120) (lf 140200551866551) (lf 140200551866551)) (lf 1630363545429098570) (lf 3244399))) (node (node (node (lf 1597575) (lf 1117009265149542484) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 8486484164185122619456) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 828759097855049740) (lf 58829979623499) (lf 58829979623499)) (lf 7986798679)) (node (node (lf 385041) (lf 14630469704) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 9150621000632472748108) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107619411) (lf 7305604289999667413014) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 117110136283269) (lf 9371900847131911159852) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 9372063007504822370404) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 828755801064947750) (lf 15101321377) (lf 15101321377)) (lf 3162443)) (node (node (lf 15100813471) (lf 1116992771199664182) (lf 15100813471) (lf 15100813471)) (node (lf 12953575609) (lf 6493992579054663139336) (lf 12953575609) (lf 12953575609)) (lf 62129856929871) (lf 3408249))) (node (node (node (lf 2483200005) (lf 1117018061242564708) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 1080976068271767624) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478226456714) (lf 7231799298206673846292) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2089087)) (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (node (lf 16174686353) (lf 8855464092651374805076) (lf 16174686353) (lf 16174686353)) (node (lf 117112082825364) (lf 8191102048734865047574) (lf 117112082825364) (lf 117112082825364)) (lf 3162407)) (node (node (lf 1319061) (lf 954862082686779444) (lf 1319061) (lf 1319061)) (node (lf 1414162721943142426) (lf 5534653800828964536328) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8634112179769926238370) (lf 891813892698193962) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424599)) (node (node (lf 15235113123) (lf 9150593966940080570422) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 7453277314084833198088) (lf 14161584323) (lf 14161584323)) (lf 131407411994799) (lf 3383707))) (node (node (node (lf 1122439) (lf 136351522422836) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1117012562409111624) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 828752501322055700) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 1187981) (lf 136354475212896) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 1144034160575987798) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 828753601236353050) (lf 122610245066907) (lf 122610245066907)) (lf 3424565)) (node (node (lf 981886983952621706) (lf 1026919677798563892) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564735) (lf 6124985639985762959368) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 909834889216999492) (lf 16040911047) (lf 16040911047)) (lf 3424613)) (node (node (lf 12148056197) (lf 1008908577555415098) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 5534689831825006821388) (lf 117111747289283) (lf 117111747289283)) (lf 16175194289) (lf 1138760)))) (node (node (node (node (lf 548875) (lf 1116994971498381370) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 1116998268757803072) (lf 11208532105) (lf 11208532105)) (node (lf 113263053914246) (lf 7305604284502109274124) (lf 113263053914246) (lf 113263053914246)) (lf 991349)) (node (node (lf 1663115) (lf 12885606464) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1144046255204073544) (lf 11879702695) (lf 11879702695)) (node (lf 16175079569) (lf 909828289731313684) (lf 16175079569) (lf 16175079569)) (lf 3260685)) (node (node (lf 1220629) (lf 9150449846254446313516) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 9150639026026098540640) (lf 135802505339063) (lf 135802505339063)) (node (lf 1144037465621479630) (lf 8191237162221244547104) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195205)) (node (node (lf 14966579355) (lf 837769591081353270) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833759) (lf 7453178234893030866952) (lf 140200551833759) (lf 140200551833759)) (lf 131407411962059) (lf 3375473))) (node (node (node (lf 1335443) (lf 136348502523990) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 8486529200181396406336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385855918090) (lf 891813890684928012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16712130743)) (node (node (lf 385055) (lf 15704342600) (lf 385055) (lf 385055)) (node (lf 62126769446929) (lf 1026937269984608340) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 6493974572352735019030) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 10256777031044682629126) (lf 9150593961442522431532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515703) (lf 9150666053121420951658) (lf 1515703) (lf 1515703)) (node (lf 7181475939) (lf 882806693175001126) (lf 7181475939) (lf 7181475939)) (lf 3293515)) (node (node (lf 1008911880453079184) (lf 9150503894947532996662) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389089) (lf 6494001586253917896712) (lf 106115691389089) (lf 106115691389089)) (lf 61030076833871) (lf 3506553))) (node (node (node (lf 10000375941) (lf 1117024658312331376) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1035944469373550664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 6493947549655459119124) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563509310)) (node (node (lf 1695903) (lf 15435874390) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 8855473099850629562452) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 7231916392896497319958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863)) (node (node (lf 1515681) (lf 1116991671688036404) (lf 1515681) (lf 1515681)) (node (lf 12550758555) (lf 6124949611188743929864) (lf 12550758555) (lf 12550758555)) (node (lf 13134604253569890156580) (lf 882806693846089776) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440987)) (node (node (lf 55528894275619) (lf 9150611981338590085174) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 882806691161735176) (lf 15235342531) (lf 15235342531)) (lf 140203773452463) (lf 3539327))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 1053965465221333064) (lf 11611234445) (lf 11611234445)) (node (lf 1695947) (lf 828753600833699860) (lf 1695947) (lf 1695947)) (lf 3260675)) (node (node (lf 1450129) (lf 131956697071716) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703204) (lf 1035953265466703958) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122060489179290) (lf 6493992592248802672672) (lf 122060489179290) (lf 122060489179290)) (lf 3408183)) (node (node (lf 2214846491) (lf 8265123228703135580212) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 7453151213295266594824) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711999717) (lf 999907981276201030) (lf 16711999717) (lf 16711999717)) (lf 3359079)) (node (node (lf 8412526040113556504708) (lf 9150503897146556252218) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 6124985642184786214924) (lf 117111747289221) (lf 117111747289221)) (lf 958563) (lf 1138774)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5771952139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515687) (lf 8043735284817523802176) (lf 1515687) (lf 1515687)) (node (lf 1035941177349128326) (lf 828750301761896460) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023543)) (node (node (lf 9887797105876965343236) (lf 126456722931776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226795) (lf 9150539935839179931724) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069697327248) (lf 8191237155624174780436) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3211535)) (node (node (lf 1243039678052057092) (lf 981879282807144492) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642742935) (lf 8855473108646722584676) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621381278) (lf 7305658340891777351716) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227975)) (node (node (lf 8191210140627843104918) (lf 9150422830154240180278) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751483038) (lf 6493974564656153624584) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 130857656139978) (lf 3482023))) (node (node (node (lf 1089541) (lf 1117012563415990362) (lf 1089541) (lf 1089541)) (node (lf 32438613270563) (lf 9371972915721065496640) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410282221763) (lf 7231979437793722482700) (lf 120410282221763) (lf 120410282221763)) (lf 1144050661371723958)) (node (node (lf 1187979) (lf 136353133035596) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 8265123246295321624660) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 8191075027137100775446) (lf 1744981) (lf 1744981)) (lf 3244315)) (node (node (lf 12282159251) (lf 9150666019036560490540) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 101166210785318) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 1071957877524906022) (lf 15772459235) (lf 15772459235)) (lf 3375445)) (node (node (lf 2886000675) (lf 9150539923744552026166) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 7453232278088559411208) (lf 4765294659) (lf 4765294659)) (lf 132507192090855) (lf 3375485))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 123151745466440) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 6493974571253223391252) (lf 13758980293) (lf 13758980293)) (lf 140204310257855)) (node (node (lf 1140957193) (lf 123159932829786) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 9150639019429028773972) (lf 12282405043) (lf 12282405043)) (node (lf 2040021) (lf 909828289865531414) (lf 2040021) (lf 2040021)) (lf 3440941)) (node (node (lf 10404224882845061103626) (lf 8265096207105371308084) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855786745484361882) (lf 7231754255613330292744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 125909249589412) (lf 7231979457584931782704) (lf 125909249589412) (lf 125909249589412)) (lf 3375457)) (node (node (lf 10773348923200854310916) (lf 864793387868880954) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1071957875511640072) (lf 1613893) (lf 1613893)) (lf 9372026984762097385646) (lf 11543085067))) (node (node (node (lf 1188989884648439812) (lf 136351656640566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1433647) (lf 1053967664244621384) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8781397857995132813332) (lf 13893198023) (lf 13893198023)) (lf 3416479)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 1117021358502264918) (lf 12148170901) (lf 12148170901)) (node (lf 53332690034775) (lf 6494001599448057430048) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 2080595991) (lf 8412724202890844700724) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 5903633718300100444168) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2040039) (lf 8191246185913173721150) (lf 2040039) (lf 2040039)) (lf 3506535)) (node (node (lf 56628540203047) (lf 1116994970223034426) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 7010429357724455305228) (lf 954875284410613892) (lf 954875284410613892)) (lf 974899) (lf 16643981319)))) (node (node (node (node (lf 1335429) (lf 1117004865827602439) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 9150539929242110165056) (lf 1450149) (lf 1450149)) (node (lf 180324806475784) (lf 828752500785184780) (lf 180324806475784) (lf 180324806475784)) (lf 8121147447)) (node (node (lf 7527046280383705464964) (lf 139650862661696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 8486529206778466173004) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8781541973183208931348) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 117110136283283) (lf 8412670155297269645356) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 9150639028225121796196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818464) (lf 855785095276511268) (lf 193520556818464) (lf 193520556818464)) (lf 3408201)) (node (node (lf 1297071879269629968) (lf 8486367065097252634678) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356162593) (lf 7453205256490795139080) (lf 35738356162593) (lf 35738356162593)) (lf 1071985919098699946) (lf 3506547))) (node (node (node (lf 4630585349) (lf 1026943869403299936) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 112155958018120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 6124994653782087483412) (lf 129207314800843) (lf 129207314800843)) (lf 25233924212)) (node (node (lf 1695889) (lf 125358553464916) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 9150593983432754987092) (lf 16174686381) (lf 16174686381)) (node (lf 1531287650685190164) (lf 7231862349700968775702) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3211553)) (node (node (lf 1237141) (lf 9150422829054728552500) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 107764488511556) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 7453376409769309945894) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 11476983971) (lf 1116992771199778870) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 7453250292487068925960) (lf 6644359235) (lf 6644359235)) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 73735) (lf 12080185396) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 136347495612488) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 8191075026037589147668) (lf 112713499443340) (lf 112713499443340)) (lf 140204243140798)) (node (node (lf 3288473609) (lf 136354072559706) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 1008926169741606998) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 8191210135125922136086) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 120409073901723) (lf 9150539922645040398388) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581237) (lf 5534689829625983565832) (lf 1581237) (lf 1581237)) (node (lf 13208400242012121219142) (lf 891817192172601406) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145)) (node (node (lf 125905692565667) (lf 9150449853951027707962) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 8781505937789120135176) (lf 55531042054213) (lf 55531042054213)) (lf 202317723713584) (lf 12482723851))) (node (node (node (lf 1187977) (lf 119859250413626) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 1053968763756265544) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 828759098391920660) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9150593986731289870426) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424395685918) (lf 828759099197227040) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309887)) (node (node (lf 6375596055) (lf 8486529193584326639668) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 6493929528659879837704) (lf 106115691372703) (lf 106115691372703)) (lf 2040049) (lf 3457387)) (node (node (lf 88859811120685952352403462) (lf 9150611983537613340730) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 8191020978444014092300) (lf 47833655337027) (lf 47833655337027)) (lf 13651122103079349665842) (lf 17046790270))))))
set_option maxRecDepth 524288 in
private def p25726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c0b14169811605a2209c06d0825105603684149b7b0f2c6de4d8580d63612755c29f1c9d3aa629c83d49cc7398c0384ea7810603d40ab4ea58a8600d236cc7970db1390e06f8e4284e70224139809a9b6b149c6da4ea38aaa0fe2750c5290931105e03684169d3f03b424c4e9d8d561bf274dc5250312145a74cc5b90cc13a5e07684948dff1d4c37f47318e021cc2359c7b30d653a5604080db04be010c04a4e9381e604b2748c08b031e3a3a6cdc13702191a6e0468d9a83f7018c0fd40b58d3602d2747c0ef10f711cc06946758cea0262434c86906e221ea746c2b901a53a2e15d80d29d130e7c0cf4e87810a3922742c6710cfd3a0e35a87149d030cbc18e4e0f8776383a714ce290169382e1408e0a9cfb03bc73e4e7f8e2a1ca63da87289cfb023414680d2888f023c2234e7b8582034a715c0b51c5604ba225c08f089539e6035828f01a539de1818e1a9ceb0c0c724469f80720262324c69f01690de632483789ce7017c0974e0f8b0a10c23ddc369033d1a5634a80b48f37383c0fd46cf8f761e6c2ff46918d221b3a737c05f1cdd39c634186de80f3017c03c4e6f807a01c2736c0dd04f6386a735c05f1c0938d61cf82b49c37017c71a87530d9e07e400880051c3538d602f86870d5e38d2714ce2903f939a632483768cd7005c05a866b0cd1399e0c8831c8e2702343894e6581a21262388c7a30e211c76380871c8ceb19d405a46978d2e02d2731ce4b033d3986341868c9cbf129c27b84e29cbb0a441cb423b810a08ea72dc36d07411bd63dd86f49cb3017c06e8171033e04b435586c08d231d4c34847078f521c1a31dc63b0f7319143d387bb0f711d363dd874c8f531eac3d4469d8d3a02d272bc7490ec21f3239cc7bb0e711c0e16882f08de70e8438186f29cab0b44177c61505dd394e31184fb0c9d394630786190c75393e23a80d28ccf038c33346d38f661b4a726c1b70aba07fa365c7a30d95392e36086838f461a0a721c0631c85392603080b51c5604ca723c6db056939163e386f29c8700ec038468b8f6a1a2a703ce07056536762ff86451b3a1e62720cdf30c9d376e3078dda9c7f362c3b14e158bfe38543b14e3d9b7e153271cc08500c606dc71c823d0d921b563da86d49c5338a43654e3b80c638e2363c16f0d3302d404b86758d2a1ecc34446678112012c04d40078d8e1b3c33386750cfe1c6c00340758d3202d2003c00700e91c5e3d187169c7306dc0fd4e378776132c2064e3580e2000c0964e33812a0ac4718c68b0f6a1b72717c08f1c5b11bc0694e279c4e02d2355c7a30d5538ae3558e298f461a62713c69b1b8a04b2370c6750dc1001e003840a9c07022470146a78f661a9a712c061007a0374702c071016a381433f46b98f121ae270bce170d8d388e0bb812c9c431ecc36346b58f6a1ad2389c1b904a919c63d987128cd71ed434b400982b21ad435c866b0ce21a5c39680b5001210aa70fc6b90f121cb270ec6bd0341059e04581668d5b1ab43c486cc9c3704b40388e198d4e385e3d9867e8d471ed43514e158f8e1e62706c08d1c1936ee0478dba9c2719d43674df19be21de2708c7c90ef71eec3bd4e0f8d9e02d433a869c9c1b0a5c128416b811605aa705c1b703f105ae081816a9c130ac4703c0b50db638163d986949c07013c04d47958bbe19ee33d87948cfb186433e864c9c0337cc3264395811605aa1c9c395019a0e4a6ffc0cf072d37f62df865c9bc7378c37941c18382070c3064dfb9bde14723e2cdeb0cfb1f1433e87a50c71376e6f98dda9bf3186c31c4ddb8c32193a6d0cddb0de51b963dd86e48cf31ea433c870707411ef63de8da09bef184c24f84ba9beb189c20384cc9be71f146f8c67d0f6f1edc3224def8cee1d626f6c1bb00691c0e33e87029bd7189432746ed8f8e1bb239dc73b0cf237a63de86449bcf147439c87bb0eb137963e28de38f8e1b8a373c2f1037b19140de86e69bc30e8c38286778cee1ee43224ddf8f561cea6eec62d0cb91d2e3e3874a9bb71f1c3d24dd9899a1cdc3a1c7c70e85375e3d586e6857b0b2415e80d29bab00bc01885469ba70a5c126478f852a093a3adc64b0bba1f143e3878e893714743d487ab0eb5124624880bf093537463128371060d373e309849f0971373600e803107ed372e0dc826b049936ae1e58daa9b9302ec05f8510881f01b42074dc78e3237163c486ac8acb15942b5860c9b87031406580349b8318442a88dbf8c8a1d9c0dec7ab0f7906ee0dd81bd0c1936f60368477081d36ee23c844a9b7312040694db7820212d26dac4731b6706242884db18172031c0d74daf8a4e0ec6239849881d70ec407582ca9b5b18b431885809b57023c23b84429b4b023c1e28da48a2711c4208c06d07861042287c513019e143a6d4c4710931369e0c4852708e614526d2c45708de110a6d1c471081d07b632283a10f721eec38241e183da078401a4da18c1e19126cfc4e10c8a1d2c6cec7c70f6d366e14c82509b3306fc1264d97884e162a6cac60f0c7615346c9c7a70ecb1eec3b24d9184c2363e32286d90f2e1efa6c6c60b0c060cbc10483209b171f1c3e24d898216059231ec60f0c3e18f26c3c4ad095e00d26bdc2ab0bc535de16a8369068534ee6bd8d770aba34ea6c2c1bf052a082a6c1c4f71b03129c27046398c1e18e26bfc4070835) (q (ReplayFast.packedGroup 6 0x19ec3cf4f459e8a37a27dac73b09713ece2958d9c9f63185433b4e7f84721edc7228342838b07140e3860c8863118c1dd840d1cfe10c27d7c5250a2d199603181b30cc93eb623383bb0aba10327d5c0f71c553ea604384650d293e9e06d80e11695027e0728269013d3e960c6835502c53e8e2c1824e9f4318843264f9f830e034a7cec47f08293e6e14682671f3306e41264f978a5e153a7cac0591da93e4e30787b90c793e4615581ec9f1f19ec3d64f3b9e7618f27c6c27b04fe31da7c5c4df08553e2635c868f012d3e1e0bb80f702ad3e16719868c9f07398404a4f81811a0a5c0694f7f81e603dc5f44f7d8cd21a02715c0611c553dee02c80349ef314fc31a860c9eef0ee41db8d5a847b09e40da8259047938c671882b29eeb062c081813a879711dc1e54f73831a0d5414b83909ee30d546e947c586ea1f127b7c52d0a993db63b787629ed703f40b143cb8796105a7b4c73b097d0ff630a879e87eb0fd401083fc8bc71e7c33d85e29ecf0b3c7b2c6eb05dd3d8e30485569ec31ce43b2854b0bf212e27afc4ab098d3d76040808504c53d6e3db87790b153d660f482fc9eaf1e7c3bf858c9eab0b5c17e4f5387da155a7a8c6191e9f183c31d4f4d8a6e165a7a5c43b09d53d2639c84fb1e8f1d6428e4f459bbe12ea7a1c5f30a953d0629d853900693cfe25584ea9cf7180c27542b7856e39ea79ec5c301a53cee38383a284c70aac131435386a63ce608481629e6f09142cc4f358c2a1edc1688e45068d3cce30e863a9e630b441a34f2f8372093a796c6170c753cae239848f01a53ca6297858c9e4f018c38d87171c2601d4792c00d03f53c8e04384670d2915862b087998eea1e62790c05301393c7e0c480ed10f5371e03084cb0f1a371c0994f1d8a7a165a78dc03f08323c662058e8500e53c5e78b8b9f01ae307278bc0dd01b22d6278ac04b01393c4e14985e908ea1752788c02302c93c3e0c5810302c53c362738d889e17179c1654ed7812a3b5c0d04e63873e05cc7314f0982fa0c0c0964f078306058a782c16302ce042c2754f0381a21252752c5451d493c0626e85109dff11cc28b4efd8a8e183277dc6330cb53be61e783cd0c193bde1e383f69deb170432d4ef389ee068270bc1b31cde385c0fc4ef180d206440694eef9cc2025a776c5c90cb53bae1d683909c3b1a9c70e4ee98b72166a773c0d7007201c2772c0d109253b8e0ca83909dc30a440ca8e8e9b7306546dc4edf8a7a167276ec3b708113aae0c880691d553b6e018840e9db3068404b8ed78d161afa76ac3c707f53aee2408eba9b730a7c6dc4ed388fa1052768c5370b393b3e352868c9d9b013c1394e4b9c96068275dc6591d753b2e16883429d8711c47614ec9825e37143374ec788e2124a762ce450f6d3b0e1e1840e9d8300cc1fc4ebf899604ca75ec6951c393aee14f85d69d730e6c1ac83989d6f06542884e939d260e4275ac1bd05dd3ace06f825b00720252758c33f07213abe0dd81ee9d270a7c32d4e7381a20e42736c0410129393632c829f073138e62aa83fa9c6f1d243ce4e35867e0e741c84e338d0601c2714c0e708ba027a712c04f0645383e18386770ddd0f1e1e483c70c191f1e12b809a8f871d7c28e47bf81b6010c12f87be8f8303b4249432381ce026a18dc31b0c0a0c8a004c08700111efe0408e328ceb020433a479b80c61e6a3dac0631c511b1e06c86c6800f019400347b382e238923d5c27d1c691e8e0438e0e8f2f0194726478d88ca38da3c5c1711d251e260b88e728f0705c4736469f81021a7a3b9c2811c7101c602f807080ef017c03b407380be01ca2a7c6110a9d055e041815683f3018c0fc40998102026211ec08504790566041815882b7020c0ad440b80ca102a04ac081012910b6043842c88130194204440d80ca10320ffc06303fd07f603181fc82670184099412f80c204ba098c061026104b6030812c8857021c215442f810e10ba04bc081012d0bce30a82f285e3185417844bf8c2612fa25ec613097912ee30984ba847f021411f4431810e10c231fc60f0c7d12e630984b88aa318442a8454b8c22152a2a6c6110a991d9e3d587728e8f1eac3a347218f561c82378c7ab0de11d863d587668cdb1e8c33646a58f461a9234ac7b30d2919963d986648e4f1ecc3c1470d8f661c9a385c70d0e151bee38686fa8dd71c34375475f8ec21d7a3a4c7610e911cfe3b0873e8e6b1d8439a47258ec21c923bfc7970efd1dd63cb87748e671e5c39947238f2e1c8a3b4c7970ed119ce3e386728ef31f1c3bc476f8f8e1dba380c7010f191d5638087548ea71d4c3c546c58ea61b12361c7890d8519a63da86688e1f1ed438746458f8619123d0c7c10c891e7e3df86448bff1e842ff479d8f3e17fa3ccc79d0bfd19ce3cc85fe802f19cc00b466f8cde005a336c66d002d19a633480168ccb199400b4e6381ba017c7314e0b80c6382a711c0f700c2388a753c16f1d4d1c0e30a87028f1f02343c74dd3811a374a6e5c08d1b95368e0368da29d5b03a46d44daf81da36ba221c08f0885028e04480a2813f022404f4445811e1112224c08f0891082e035820a84ab023412a424d811a0932127c08d049d094604682509b3302346cc4253811a094a09dc06902750276044809c8137022404d40a1811202826c4c08b1b110596045816482c7) (ReplayFast.packedGroup 6 0x137425584c708ae11745b78b45010e118c1dd842b01b217ac809873116d23e343244c4d80d2019c5af8171019602e424c806b16ce01b45b6805d0bd6404c5b48b731f1a0384235855d189a103400780131c55313638c87171b8a01d4005812e8937146c36e806d00ce126c625c14b17a1126e80d86dd019602e4035806702962ec424c901317ae15742ba849a8f0f1c943d746dd8f0e052c36e4c4981061b1a620c7290d912cd61438e76909315d424c449b8936212236ec6dd00da2cd46fd480388b22fea36ec78708321a4606580b90926113424c85eb0bb6404c035880318e23264640846b0d22310464a845906b22fe40408db10dba097c1118c68988301ac638855d051211ac06580b90926113424c85db019200941dd8ffb0b0616148048c7c8d2301ac6388c990aba0a24235844d0bb603240128691192a0eec7fd85830b0a095463e469180d631c42f58c8101be3264144844d0bb60324012845917f20204625824d18fa096c71d86910d3d200e22685eb0bb6115c22e8c49100631345fe8ca1010211ac6204c4d9892021c2318c419896053c6204c4b818e02e402e802304ae0d840b181af0dba315c5f98c87189e00e414486c68dbb01a402e80df04f6381c15986dd0d161a7c5f5817117cd200e06380b900d601a402e802318da30fc63a8bef01be3e3423180391006095c1b0867502c606bc0bb817119c5200e0358c7718ea0324012824d0b3631ac12d85851005312606380b900d601a402e835d06b206bc6208c5318da30fc63a8bef01ba05c47c6808708c600e433a86c704b631341a78c6a988301a402e8c411896321c6308ca11802037c13d8171010e118c01c8e04988301a4033805d08d6310478b8c5d189232145fe8171010200e463d4c418aba0a2423580c900d20174012808707763fec2c18585049e31045f88c7918aa00e406b817118f701c43418ffc8f0f032c06480b900da01ac0128787191a31bc24c84930832176c2268c8b08ae404c6478c9108c60eec144855d1ff6160c2c2900b18f51e1e0a387868937126c31f4787a036136c262806700da404c69080cb017212642ed8493018e01ac034805d20a235946b48d2f19a63414235855d0a2e0a2406e81710c8e16d43c387010d963c943245051889a01b4035806900ba106401f8d3119aa341c14480dd02e201c433f86811e461a2c6b68459012e30ba71cc027003238e2807d00f001e1032827c0c7004600647b5835b0251413608b84b709b5412e13d87c70565412601d8096a08f00e47c28096a08b0d740b150438876165a820c4c70956144281fc1b3201940f680d84daa077186431d5039877610aa81bc55d0b6940d60bb8faa9e23031c7885033894212e439b874b1c8a138c753819f06d60d0a818c6ab026140be30787b98f7218fa816c3031c4d3f867f0863ea057074c2a84ecf812e3b3c08b45e7851209ec5eb85e7178140a67be80729e3300540028f18a04f00fc03983e50e1e1a02812c52d0a95408e0cc851e83ef39bc33f81f70d293c6e1db8f1aa0431db47b7475b8b521d6a80fc1ff0d5a04ca3e1c64f0f861f323e7c3a10e161f3a80ec7410e05379e6f384b8a037032c05c857f09314066313852d1b39405e7998f469c6f189c71b8df4a02b37d43abc51d0e861d5a809c0cb01723522808ce190261403e13d8f26a01b09ec3cd4007800e07ea805c25520130d7412750078366401614481fa882f370c20b500388fe105a800c3c508853ffe319865c9ffb09fc06d80749ff710b42d987530e5d3fe626f815a86f3060414583789fef05dc07b81329feb0f4c3064dab89d236aa7f9c28103fd3fc6083813a855b15740438585036e1e6c0fd87730da20ab438085b29fdf11ec2c783d308891d466cb877f0ea13fb63d387650a953fae2df8fe98c62196a7f3c3df1fbf14bc2a54fd58c660e0432f4f6587ba152a799c3df1ec13b7e21d845e9bfb14b42a584510e6a1daa6fcc79f0e6611526c9c5a30a62161a6a9c08f011a3b7a690cd6b17ae10646b84c258c2a3f52422cbb11a5e1064698483b9a4e34cc2c28d36901714bc2a6876d9eca1db23f0cdf91b263dba3ecc7e10fb2136440587fc8fb3202c3ec87fc906718a42988d9c903b18c46fe48198c2e1ffe1b3865c8fdf184c16a83751cfd1fb612f8c248fb31f643f747dd8a5a18446ce47d98fba0ce406280c301823ccc28887d90c5a0e6c3f68d6106ea1ffa3f6c7ed106613ec41d47ed89ee13f442247d989ae1fb419c8f330fb203140608511093e34846a9881d1031354e06280c10a2213dc27d883b0cb6031405b8d498bca1262690c089186602346a4825b04ba354c10f8d209e673f2c799881d811e0224016801b1fbe031405b85790931206640c8613103a0f6c7da4f33818a02dc249451f9bde147a39dc73b1bed202e3078f931e66202a3cec79d1fcb1cfc25c4fe38a2219827f0cfb10f4d3f7e1fd845e9fbb15347edc7690dd13f6616782f09faf119c2da87530d39391e7918e469fab06f472a4fd3811e022c28284ee9fa3109c2704fcf894212ea7e5c08f01163f2a7e6c2f10e831bac3a04fcb895613c27e4c79f1f8f19ec2ee4fc58efe1be27e1c79f0ed2152a7e0c77f0b1137c66f885888f2b1e543cf4fbf811e02347744fbd8a5e15327ddc2d10dcd37861b48de09f7300a4060813a9f6f))) (q (ReplayFast.packedGroup 6 0xc16033806d17a201a45c084cb08d2032c064871d0eaa103427f85590aba191c24d8bd685f30c040368067060a0be45b64305877e0c041828690893717942eb430580d2019c18282f916bd0c1611184cb08d205d428d80b90032126c114809d08b21f1c17c817500ce01745b2830516d22dbc0708087106e381a3e3c0b900321f1a24dc49b0452019c5b482f985f220fa24dc0e104f6126c0638067004620041ae8363107e058c5a28b6101023eaa24dc06709360d6c41f8b6504be2d12348c30100d6019c5d8814b16cd0c06348803f06020efc401851b0a5220a406e8175105920fe011801909aa04a2414c06d18b6052c68348038602200c414806d029e052c62d4829860201b464681471a0d200e06580b909261a4401f8301077e01b40cc8803202641446b8480382ea037406580b9092601b402e814b1052404c64f846d00e219fc7d4869519360204401482f86061e0a416ce4b00e120ae33f80708fa7097c04c469180da10141808d650296324a180c69108320efc2348405019602e4036806b00ce0174415817f099620fc69783010932404c2f58d211a9e157406f900f00050c060358d2f167e132c0bf846900ba12242948d0509b2037441687d3189620bc180863f1f1e178241fc3bf080a1064415806b029631c41148c4b190120ae0348cd30296311a36ec5291a091a461df840508321a440a586dc8d2301a462384cb0d211b7620c8405077e032c05c806b00d2334c6978495189617ac6a7469188d2032c05c806b00d201746238c71092a05fc2f5882b19022fe40408002880b009c00c840507f2032c05c857b0929101636e814b08091306034806702ea05fc5bb4405877e130436e8691080a132c1eb8643107e108439187ad0c7e20ba41fc6dd077e13043488405099605fc2348229107e1174035805d17de2fcc22b8bfd010e000a41fc469089a10140bf8229099601ac02e808101ae115c1118b7318da319441f8e6f03ee40425b9c0d700720204035805d000601c4631868104be1a2c04c483f80ba3214632878d1d0a39ba202c44d00d211742948be7187605d4202822918851016034806716be035c01c806b187e0174202822318791a4603384c10dba0f5c1df8069107e132c3488b5e907f0efc26086dd07ae1a44033846900d22d7c41f845708ba05fc5b78b45019602e424c806700d62d9c02e90130bd62dcc5b48fad0e2e3ff241fc081010e2d1422d8b6e906f019c0358b6703660c140348b5f02fe0174324875509fe1e6c32385db0196032403385590b52175c5b94835836607e2414c06b00da31cc13d82291905208e11c8d768f0f16a41b88fa089831b74260814b00da14a4013801918b61f54033806d16da113422e8c5317f513061df84f50dba01b406580b90926052c22b8c9b107e130427584d707ae208c41b863f0f0e106a411c06d09be3c4462846dd80da009c00c8c5507ee113422e86dd185e019c0368bd101ae411a36ec027003231541fb845700ce0efc27a80690dba2dac5c08bd30996413c5c684ef10511b766228027003231541fb845707f60efc27a806910461b7420384cb209e335c65284ef09be15c441a4823819602e462746dd87ae136441186dd105d3116013801918aa0fdc22e844d00ce0efc06580b900d601a402e8c4518de2fd40bf803901ae38e4633840518fe17ac24c852902a1315603383bf019602e4036806b00d213145b58c8d188a31bc62a8c590a5212642f58c4b18fd3156034806703320542414c4df1051314e06e9046989711a402e817f09961f4c001c0df04f61a54715867f000601c2611c55d200d2e960db879a96e33f6c2a84b4d850238ea421c0df00da01ac68b8c23007a210612f8f850d3d20ae05c80190139101613d81b304be101233ac0b90032026a202c6750132101434686cb03f5126e0648067004a095c126849b169a09645a8449b84b6097c5d243bf89360efc033882b0a46052c5ea482b89360efc415841900da148c420482b89360efc291882b0296051c6844841829635ba415c4d51056052c6b4482b81ba009c00c83f7089a11740a590471865201e2918d688937126c403884310562102421c0cb01722122415c40710551b7636e863e900f40f462583bf0936406c42180cb017201b403580690296051c0928d3119aa341c4158807093217ac30e8d510c722dc43c14c4b877e01b40338c4a989f15ec24c4b718f4e1b947ec483f8c86136a36ec7a70e7212fa1dfc06d077e327429186dc904b117404e46dd89360efc06580b9093215ec2ba883f1082406c421861b0c721eb43d287230e86106c1eb83df104a131c24e8df510550efe36e841909360efc06580b900d612648098691192231bc2ae857510810efe36e84190a46325c2948c5f077e009c00c87d589aa0fda1dfc0dd089a11748238bfe877b38643c4430580ce01ac5b3827b04522da2180c55d051201d438b840d00260efc1de8e49060a0c0431c86730f491b760338b6b0dba053c5b146dd80ce2dc4291806716e2126c06580c720361f5441585170a22136c20384ab1082131c323806900ce2d7c0b8806b16ce032c05c805d0932124c2ed85bf08ae11745b98b6f168a0a2406c8fd68937032c06380b900da01ac034806700ba146c36e901b09362db45b58b5f16e21264249844d029e2d8c0b884db0a22) (q (ReplayFast.packedGroup 6 0x2edc5f08bc702e20edc02480e104f6100c35a868b0cd21f1c0d98bbf175a20dc7b8824d171e0cfc7c3483784ae09b404a8b588fd70d246e54665823209cc2008267055a03240638463074e1fac33280b900320ad23f5c789029e03cc06580b900d6019c22f84930a4613543f58bb5178a2f8c13d84cb173a20a60b880e11c551fae22f87e98fd60f6c3f4480780ce01ac02e8b93172e2e2c7d3827b0c8605dc2f347d582fe132c070827b1c551e260418081010a031c03380230f122d245a8834f02c51e2604180870172019c00c8801013a11645c744038d52100c34b46dd85fe3dca332c32f0721179e07985e689371b0435e86ab0d2a100e201812e880304640a78273055a106424d8401104a19941148d008ccb01ac4128cfb01e6032c05c805d01be390c13d867f0d4e0c0468785230926404c22c8d111a1a2004791817719c9100624d827308320ab401d8119029e01ac2008cfb1826088c39380d719da1134114884119ed100608c8229093604640a78273055a1b7420080d701be3052200c72708ae11340a7866508011c9e06580b9004e00643ea8492880300ec079805d182a10041118cee8ccb00ec0798e430cfe1c9c60e8223010e0eec3328c108e4f390c340868b20911b7624d827308320ab401d8119029e03cc02e8c1901ae10041118cf28937126c15645e78bce1a5a362c4dd0855126e06e803b0935179e351904c893720a40384401810206cc2008e6f07fe3df2200c1b30102035c737867f0d4e3884332812f080202bc0fd42eb896a183215ac35d0135099e114811980ce01a408c82ad021e099c15a86af0d621d4c38e815104e6019c5e783b700d22e040358bb10196031c05c806d0a52126480985db0bce3484235855d0b6a103432384cb1f5e2f5215ac06702321e2429480b900d62ec40348b81055a03cc7848bcd018e0eac0d74267855a019c0348119170203cc0358bb104e620945aa804105d6113422b8bd308c60eec13386a91e120ad45e6817709362e32133c08100d6019c5d880c900ba0094394868b0cd21f1c21681b3177a160c5d4824f04ae099c04c80db17810ad608c806700ba0ab40358bb100d22e044128b5505d61134139845717a6118c1dd81f317320ad40798f09025e2f342658bd5203636d426d84ab093613c20f9c041010203cc0b8869101b21a3434486ab0cda1a540f9812c85d7032c05c8493056b14a43c441198232037c06b827308320ad46a78825184d0ad608c80dd01ae09cc20c80cb017217ac24a8499056a117436e42b58a52305a0ebc6c503ad0466156803b00e20ad43c486810d1619fc39382ad007609cc06580c9017201ac0348025104a04646618c090a52124c24c9013089a115c2ed85eb19b2026466b8ccd08d6157413f85b30b0a095c2c1824f1991046634086a3019602e42948493093217ac15680f3007601ac0338019004a406c26d84b707da04641758db106c207bc117478980ce0ab4087806902a10c060bf84cb025d0ad633f86a704e61064156806919a603cc15a8529100e34142658788856b09cc20c806b1a5e1a1c370867f0e4e388406580c9017201b403380250932404c2ed85eb1a42353c235855d04fe0acc71d85b304ae3e8c6a24273855a032c06380b900da01ac1808273106e34c429484992026176c2f58d711aa209fc06f8e430d0e1b8415a839d035d20fe2be84da904b02e400c8824906f053c13947d184be02521ecc17f02590e9615583a484e701b41398d0707b208a468143d9855a01b41398d07060201b40348cb501e601ac67e8e430cfe1a04351868b01be00ec08b84b7106e342c1ed83d9012e306c1118cf50cca021c3e884591a2520de036802700320fdc226845d012e306a414c17101e6037401d86810d0a1a8c3618117034212dc28d903c90070324063834b0721200606380b900460064822809a84e7031c0368069004609cc0b8816f02e6329c2028cdc8f171a447308e4284e7032c05c88010926113424c8301055a01b403582730bd61e2c6988d2b0446210a3c5c5eb0bb6037401d80c9018e01b4034805d00e219fc34086870d4e1acc34586e10d22302c614878b0f5609ec15a82ff18720e741c8834b067e3a9c6074273819602e4400849909260c0415680dd0076006422e845900e219fc34386e104e617ac2ed80dd007601b4035805d0bca200c4148d3f1a8209fc791482981ba02e400c904a900701b46ad808700da01ac0348d2b19a2356468e80f31eee1992400c301055a037401d88011c661b02400c51b060203740d047c7810a06dc334469380821a4606c80968ceb010408b44ff8d4a1ada24dc0c7004610161a58162877f0104182c0d91d9d0c06033806d17a2190c20f87230f5a18fc3fc42f98c0e131a156c06d00ce0efc18082f9055a0c140a58b6c860b01a4033814f02962d7c5b184cb18990ab606582f9017212642498301080a0efc036806b00d2019c02e8bd117622e045e7846902fe132c1db90130bd6179c6908bc10aba103438e849b16aa11645e98675055a09bc5de42f986020be418280670a52052c5b1449b810209ec06d8648860b0be418080670a522e6217cc6910a360c0420283bf00da019c0ba82f916d62f445e78469076e0c1424d8b550cea0d8c41f449b8d26032c05c806700ba020406c80450c92179c24a844d012d) (ReplayFast.packedGroup 6 0x3fca2f3c0550251174e313861d0c462cb22e8c4c1150a168c54544c18b52169453f4405954a0f7453f440395a20f84553411980720462200c1b3050e07e2071c0e31e290c3e25584ec860b063c7b542d38c1a0f1c156c541006909ce2b39002837f06fc3c7411981ae3e0c03840cb872e3bec1c840c988f213a428a40b98a8610e42cb40af8ba203442e940278c36009a02ec2cf1b39009e2968fed0c7100662ae900480130064013811904e60ab406580c7017201ac034806700ba053c05783d7083201245bd8b7705a6126424982292026176c2268b7f1712038413d846b0aba0324400845916ea2e1407a816f0012137c7eb84dd170e191c28a40c980ce01a40358b7b04522dfc13d8b7701c21134169805d168e117c363830516ea130478884e9170d02be08c8019029e01a4033802704e60ab406580c9017201ac02e8025015e2dec5bb82d31706124c412844d08ae2d1c5c2804108c60eec34886890d661c34215842d09ba160c7888b7501ea05bc363815705020cfc12a8b7c815f00ec03480cb017201ac24c8493029e176c22680af104a0c3c6568c030452088c06b8caf1956097c13d8e310fa50c3e41280cb0172124c22682290446404c18780dd007601ac03480710cfe1a04710868b0d22301c6118c0c861f00ec0358069180a32e43c58cba815f032c05c84990bb601a40a780c900d632cc66280dd0452404c6678ce104f6390c2ae867f0d0e38843708e3b200e1eac6658cbf0fd6336a00cc027023209cc15680190a4614a406480c700d601a418780af014a10040b7817302ea32a466f8cc704460d2c1d3839119820bfc70b440180d2031c0118cb702f60604651840519610c3e20c803b0a4614a4034806b00ba0c3c6598cad196e20941148469180632bc04080d704f61a5c34582230fa232aa187c0dd0076146c41640198a4614a40348067004e09cc1568b87098200643c4830f168d0066234806900ce02e400c8825013a20045c1844d08b22dd41db8b8501ea137c2158e1f02b10c3e0348067004e09cc08c85290a462e1c260846916ee0ab402080d9060b019c034806b16f601741148b7f04f61a5c34587d104462de2169c0c900d2019c01280850102020c5be8b4716ea09bc1a7824c84cf128425c41f380823b62013c2ad04e60464200830f04ce053c169802700320fec26a81f3060a0fe422680f30196031c033805d104a2d645a5808708c60eec114817116a6038413d88290806132c3948b5b1e0210aa182c06b00ce20945a741f38032009c1fc844d07f612dc079806b00ce01040f98305172507ce02080910032009c1fc844d01e6032c06380b900ce01740f98b9f0932118c1dd85db0bce08a45cb8fa70cca05fc0bb817d17422e2c5cd85170cd2191c32c8785206e2e8a2f3c27b05122e5c2f48ba285a7179c1eb814f0e4e11341f6822905a51f1e6f7852085a7010404080f300d6019c02e87c717262ebc5db817101b21a4423183bb1d9e1a34344868f0d4a1aac33686b30e1a1a54361811506020b4c215827920651f1e048806700ba07cc5cb8fa704f619940bf8ba10a4640f2334c06700ba008c3e38fa51729199602e8041010203cc201868b012d07ce020808101e605c406c81f30d21179e0a780f30196031c035806700ba20943938b5916962d3c226808708c60eec0b8822916a6038413d88290806132c3948b5b08560ffe2918f00861f0c3c13341f38d1a1a2c3558403025e02cc1ff81f2893713a40b2430f88ae1c9a133c4010232053c15680f304e6032c05c806b00ce017413387890cca0c3c0b8849b0926113422c85e7176a2f145ab827b01c21a4c34584028bcf032c05c849308b211340b880f300ce01741db80492036179c05980a908d6100c345869120262d722f3c0cb0172124c22c817100d6019c02e8669169e2d4c13d80e10bcd19a606580b9092611340b8806b00ce017406c81f30bce2ebc13f90131775126e0a78789061e03cc28d852309aa126c1db80490fd205c4033844d08b219a405484691db22d6a334c06b00ce01743348baf03e62d4a334c17101e601ac03380e11db22d3c3ea8b5a893705c40358067176a2f145f1827b01c2132c2348e2a861f126c07980b900d6019c00c8b93173a2e5c13d8049061e148c5d0817f08d2132c7158fa708b20272187c067074e032c06480c70172124c8098459174611ac4038f110696200c2748397061e196a24dc0f300ce017441b83b70cd202cc05880a908d611a424d8843167e3a245d1884117412cfe0338bcb10822f22421c06717be2f74420c523202520de079806b00ce01745da8b9d178a2f6413d817101c20e7c24d819e8ccb09cc200878904ce04640a782ad01e601ac033805d0cca20dc23183bb0cd22ed45ce8bc517b209ec0b880e1205919a6079806b00ce0174024884117262e6c78486a90cd206cc1118b9090830124079806b00ce01744208bc3175e3c2435486690366088c5d3484182e20124079810f0196031c035806700ba03844208bb30c860e7c13e88290936132c0d18bb90a36410426d484181c205c4079806700ba09ec03a8e270cda0c0c0d98223175520de035806700ba2e7c5db8bc717b605c4070827b073e0c0c24d81a31c4e146c235901317c9199613984010f12099c08c814f055a03cc064806b00ce01740128665173e)))) (q (q (ReplayFast.packedGroup 6 0x2752687c36d074530ee6228c3b157533d631a8cfd0c19268667a89a0931f0db44c749fb93f613ec4fb4d0d85a239fa685c0bd01760e5a4c4c93f04722622684c59d0b7a0932681c2db05ba00d267ec2e119f934060298e288bb302f405f85d899fb0b8c01a49df88e6124a001c063000526864ef837513412d8e1908cfd06392ab65b18aac99fb0a5c0c8839699f704dc18d4ab78c160c724fccd7713e5270e4fc8d7713852ab655684fd156d33de31b860c933727641ba899a99eb0dc41b689968a2b14540c9831a81ff03fc080860c99c318646704cf386da2d42677c3710cf92dc6258844485df2dc41774ced84be04621ccc0bd01760e62672c2010641338e297858698ef31dc31c4a4987c229225aec5a316b91f3e15587ce99c3188c31289be99bf02fc28c4cdd86e237cc5a84a4987be292266dc5070cc1335e30881d31c7931162508c4499a3168c2ef4ccf8916120c0694cab8a6216222fbc611195514fe2fb854c855b14fc1564c5b98b600d2666c4f50cc1332e1f384c69993395c267476d8eda3e5a641c4f51905331e0ed81e700692e8e38686888bbf184433b87b717461e443bc85df04b232e2662c3e107be291a659cb4f19661442623c1d3188d3306392876a997f16943284cbb8c2219da65cc52f0b1132de0e9880a8bf718540e98de91bae1d8417785fb0a991c261558d7b0e120e8242cc8591bb92dbe7998b6e996b1e7c2978fc0996737742408b4e996311e42884caf9b7e3e5a656c4bd16fe3f7a655c1d31d69301e6038de899530f841234ca787c2306a652c611174515465bf855099470f8461f4ca18c263d12384c67b0e11327e0678492993b168427a8be299330aac64c4c9b8c62197264cc79503da16841b38ddc8f2b0aac3ca4c979e92373a64ac62114b5324e2d1874e85530aa415280b4991f02fc28b4c8788f21112642c3db1b9d320e2d0865a9903181432e4c7d803e00cc1fb4c7b8aba403263cc0b7018a1262123c49f1809009601281c9048e034a63bc6190c3e186c4e94c758a7607742ab474d9cbe13dc3a64c7388f211ec5f149758a62168c2c4496d98e625d427b896c98e713ec27c896298e30b3c37342e785ca0b9c01a4b9b9736117a636c45f18d7039c24c4c6985560e82632c28d049d318e0688510981b13dc3a68d82979730343d04b5789f6188c325cdf30c951d6e27d86230eb51f3e3e7864c91fb3f1c3d648ed8b4a161c2f9864c90b316842ef474f8556177a224c3c508911d1e26687470e9d17de2fb876c8fc315fc5e58865179623f42bd835d11f63fac47688590fc223d247ecbcb11f62f2c5ab88fc85770aec11746e78c2a1b9a630c611177d2f2e2bf8bca98bf0dc47294c5d83a62ef262dc6350a82183262bc4fd09f22bb2628cdd70ec20bcc628854e98ab0f1402b83f8979715ec1ae902f10ce18545e54c53a05e23c2628c3d7021e131a169c63505a5313e2558059189b01542634bbd8c2a2ef2625c37103d92f0e2d68bc31c223e82623cdd7178d19e633c8638988b129c5594c3f987e3f7a621c3df1fce30fe7f2876a987b128461dc49f15c930e60e98dc098530f7c6024bcb90ba2f2c4784c2380b20fea60ec5ad0c42192a60dc4a1180930661f08f608f0b08243c24c159f9a12fa609c15f071613b4608c6030cbd1f860e987e08ce70b3c3148672981f074c30c86e58c721e9c37282ef0bf63652606c75f09f61472605c63506412de624f8b791fb1301e3b08fe6980b184c7da4c0387be12f2163c2c71d152f960e9853117c12f8e316865a97c33f745e34bdd83a60b3c4054bdb8c2a2f2e0e98ba29793074c5e3c2cf05dd2f161e88ff4978714c42d68586977f14bc7e14bbd9ece19123c2c6350f092eee30184ec977311b47034bb789f6376a5dac3d30a8d2ece2378444975f0e1c5d6c6330cbd2eae1f08dce974f0dc47204ba38a5e38f25d0c46f09312e7e3b08f96973b188c27e8e40973711bc2254b97819e0e625cac32b06352e4e307861113052e461b48f3a971f06341cb4b8b85a240623a6c74d1e8d2e2631283710c992e1e6f18eca970b18547dd4b8386da39446d08eca96ff1cfc3b54b7d8c6215b25bdc18b020605925bcc74109752dde2b888f896eb14b47e14b738ef62dbe3c885dc96db190c5cc4b6995aa16a45664b678b4a16b45404b658b4a16b45674b6389f213ec5554aeb89fa2baa5b0cf311bc639525afc5a315a52d76203855e96b70db44ff4b5987be373a260c4c1150d1cee309873a96af185481d4b538c1e184c4af4b518b523e820f2c1e50aad18ee30d863a8fcb00243f24b4f8c5a197a5a5c183035d2d26308852f1ead1f1631287c4968f01647514b3f81b23b5a3e8c0e10fa107ce06c81f2954b02047fe4a8587ba37f23e9c17f1b8d19d607a86748087010c3e9484382f63fe23d5c0e10f551e8e23187a28f2f0a143cb478d80ca1e32064c18f0191126e0c7849a90830dc46f54837832a3932416c0e701391a7e06b869e8fd70a5c3f54825831e3c32403c2951b31200e223844509560f1426348018aba001a3f4c083010a3cc23eac4810f1f0a64069478b9b1e3d72132c1d304c91e2630e8f4e8f0b0b7c18e47278ec21532370c37b0cb91b1e1c08ffe8d23182c19046878076398a334c47b0532164c2ea40079e32001a28ac481032a196428a4665836e) (q (ReplayFast.packedGroup 6 0x2f9c7bf8b5b17de05b423484cb0602000c6e28bf30d0a39bc83046db83fe414c5f3818517d603740c58be90106064c5ff816d019e02ec1cf90570346146c24c8b5b17de0a1c031816d0bb617943d58c011de61b6a82bd05317ce06145f580dd03162fa4041819317fe2d6c5f7828700c605b435e86c30d2a38cc234855920ae2fea829cb5b17de0c0c143905f20a62fac06e882f1c2e4172830c21f17d9417e3578e1316b62fbc181816d166a100406f905d97da087c5f9505b8bd2126282cc1c504a9415e23283cb17f9415606f9050a0a706140c18be71c462fa25d2cba517ed41464ed8b44a09f085c5f7504d88d6119c5fd8dbd17f93bae13f8eeaa09739bc5f6421384262fd21e8c59907a141260c8813aa03f09f41458bf3180203bc23a8e789fef0ee42164eeb842a2fca0ffcbf3002308a45fa400d82fa0184181800d00ea3924365801103fd0036005800d203d38d60ff86ad1fed1c6e1d68836847709e412c82b11c6a08ea38cceeb17e908861108bec825f1c6438d8dc51c2604bc00881faa08f05cc13e8694a08b17943344e7d84f60a045f98e7d17e1410623a86590a46145a81ecbfd1802159c1e54f7b878e3dea81dc25917e140de09d8be6a03711a480d8bfe85670964159503588f20f42819c139063d2e961868bf4940336f45fd482b810a2e92034c05902da05d40b9817102de2ffc5fb8be717d211cc29180690116040c28b85111eea195c273831303762802000c1fd0f6a3884000882aa05b09643b9501b88c62ff40478066a0332d14110c22117e9404e1068bf4a0232fbc5adc21717e9280e0a28bf494030f1c01a49db845a2fd24eac55d076e11ac20649d381a611cc77a49a196b628d2013c9a113a223b401389d491db23b4501836913a527464e88a3706d228024d0c9a1132a009c4c9c993133a0dd44ed499386e20db44c9499591da0dc41b68994a01f26844ea440388062c62806c5071de93bce23686948d73015c094440982ee371435c86c3025e3bcc0ac4013802610224c7c371131d32564dc89f506d228823ddc6231929055e07b868d0d121a3c35586b30d86388c3dd8156a01313642875005803e00cc1fd500385aa0da473f46f385561bca7fec3ed1b8d3fee27b8dfa9a830314060808f011635026f3cdc707ae379a7fcc0c301821f641c84ff5811e02342ce4e838f1a3a0c42142e9806600c417442f987da0be47a94ff3806212c47f6c4f11e9213aa7f2c08d011e3b420efc53b03be3d4a730c2690ccd1a7e730869e9fbf13a46d94e859d0a3bea7eec45901ce11bc24a4fdb9c2a152a7ebc1d320413c8622e8f209fa3082c11743258c6a0c921a3c239068d3f3629e85989f8314f42e2859883db0da40f643d187a21394225430589e20c1427547ff8b421ffa29fc1d30a7d3eee2d08fc89d83007c7604fb58b8a1b1a7d7c5c517c537ce24084791e390b4e67e82d28f7f0e7c13e87be85630ac47374cc997c63b846ee464f8c4633243274dd99b9e127c6ec4ab786ea0b541a14a39894e3f422dbc53d0b6d040607e810109d927763018ab691db28e44ee8375133d200623588008f9702bc2ea84810cbd193614c82548b0f19343bf858711da17bc6f9464d8f961e7c2f6864c9f5711c420a46f39aee0da43794fa79bd6197a7d1c4ed08853e8601683f89f1f03dc0974f8d8b8e09242cc4f87838a09327c2c18d06aa3c127c1c47920013df626e81649eef0f241fc4e71838a374a158ce7105613da601c80729ecf02ec06784949ebb064c7f84f5782c63cee00e8f3a9e93063c0b14f3d8d6a1afa79dc03107f1003e0078015802a1e6a643c3c5190d19b6236851c89531aac33684a919bd3cde21d84f08dcb1414276453f8dca17cc29f4f3180b207ba1e9c60709da13c41e98c869e4b11e422147998f32157a78cc499086a117a78bc46f0b76165a788c1a506fe0eca71fcb511c7e3dba0e8c1d11ca92dce5b985869e1b01646894cb58c2232d2785c4df19cd38b60c1808b01da38b2784c03b01ea03740ac8d8f00e5019e0748067032a21ea77dc4630776102276cc0f502de05620e3c251049a071c2cb4ed78206126a75fc17f1d7d3b3e074852313bd3ad6073846f08b2027401084429d4714dc2cc4e8b8b72166238fc7390e3d39de29e8f369cdb074c7b7434585a20d12731c5a10abd133624f84cc9cbf34c472bc4cb1a69394e3048e4d8c020c82725cbb10aba2f423e8c0410fa1010e06d80429c8703647364b938c2a2e4a02ec61500b907de03181f69c4f01847134e3b85263c2a71cc17119bd38ce366868500e200140fd4e29810640d270fc6131ed13866316865b053e2d3a708c6310b9e1972703c05707ed37f60768e4e8c77183c31d45c18b823cf26f7c43309d537ae1c2838301a5372e2cc88070ad9371e044808f08bd36c6045808f09e1368609b83209b3308145c74d958c12180418f4d8f8d6a1a0251ec195072d27564ea8a3c9ab70b5c7bc4d598b7a1662130c23904c1350e2138bc29a330fac25684c68b6f16dc2cc47ed9a861fb468c4d13811e344a6a2c28d04a1350628b84ee9a7f0a3414985989a570a341264d1d84720d0a64fc0bb193d345e0dc82529a270f1401a4d1188de110a66fc0f3025d26264c4890495ff0f442214ae598ae2b9427d8afe96a702ec66f4a078c2a2d4a4eaca0706d2) (ReplayFast.packedGroup 6 0x168400c8bff002a2fa401880230052000c04280870fe62fc45fe847909d2112c0698b530b2a2df2110c16117de00645ff801517d22e945fd8031000603441108085010e2fc45fe829909d2112c60085190b2a15745be87f2844305845f78a0317ce018410980750d96088460082991c162fc2110cba517f6084c2ae81fc82c300645ff8161052a2fc414e8c01010a084c1478bf320aa280c5f3806105362fdc0be86490e62089c34a86bd01a2000c1108beb073e05f4288851b0345089e00a8be9174a2fec26e84e90f462ff2110c161052a2fc40428213051e2fcc82a8a0317ce018414d8bf702fa1924398829d1802034400c8bff002a2fa45d28bfb0a4a08846d98bfd09ba1e8a110c4791fbd058600c8bff025e00545f48ba517f6280c5f38061042600c4011802900063c7c2398beb01a605c40748b450a46144426e84e917fa021c1dd86971cd61ca401f803d08562fe45f6844d168d04be01180290006035443d4019a02200645f5816117e62e945fd8227180215745018be704262fd409780dd044104be0bf84cb001d00660b08bf3174a2fec1138c010aba0c345018be7000604bc00c87d305fe0c0c38c8bf6861b2e945fd8a0317ce03c4146829117e22fdc18186ad1d7d04be1138c0102c22fcc5d28bfb14062f9c078833f025e0a445fb830306f23a7475f412f974a2fec1138c010aba280c5f3817f099600545f48213004638b45fe812f0f19089e0b08bf314062f9c0bf8ba517f6132c10980f105261bf4715815b802a2fa4018802f010a021c5f8815b17f908861138b44843715740074161a0aa00665018be702fe2e945fd84cb002a2fa41098031005e003c2ae8c01003202140438bf117fa0a640adc47b0b2609540b0844a8033280c5f3821302fe2e945fd84cb01e238aa007cf27001e103200acba517f6280c5f380610426020c0bb8b5b17de0ffc5f9830d20aa156400c8bff099611a4324871d002900661108bf700520ffc5f9821b0046000c1d680d3003230045ad8bef14062e945fd8be70cb2056c80d80ed168a2fac3c182ff1d71056e00c8c0104422fdc32c802907fe2fcc10d8023000641541d680d314062f9c0bb808300c2084c07886970d6a140417f839b067e056c26e8b528a03020c5ad8bef14062f9c0bb83ff17e64154186855904261ed2110c3ff17e62d6c5f78a0317ce0c0c11043ff80323004011802900060a4c1d680ef01a50eb600c847518010c3600c8c0108ea2fcc82a8a0317ce05dc109808300c20eb432487550d2e1b545ad8bef061a2fd41818bf705fe086c00c8c0100060ffc5ff85d917e23ae45ad8bef036e2e945fd8a0317ce132c0bb82130062000c323850109ba137c5fe844b0b0608fc19f83a7072117665d28bfb14062f9c001801918022fcc10d830d05fe2d6c5f7830317ee2fd41ff8bff099600a401180d320aa05dc109808300c20eb432487550d2e1ad407880310bb2191c28084dd09be2ff42c9844a8bb3000c2ec839b0b260cfc3d543ff874e20da1d6ca0317ce2d6c5f7830d06062fdc17f8bf3043600646008ba517f6000c2348bff0cb23ae2186cbf304362d6c5f78ba517f6280c5f380230052000c1108bf7061a118480d80d301da2d143c18bea861b2fcc1108bf720aa00646008a0317ce05dc0418ba517f6084c07880031c92132c8208bfe8443086c82a8b5b17de389c5018be7004600a4001846101a603a40768b45105e2faa10dd055003230045ad8bef14062f9c0bb8ba517f6084c07880310006034414f829917ee2fc418183410d6e389c0ad846908c613745ff8bfd0896172c28c401996b62fbc5018be702ee2e945fd82130aba11ac00c821b17e6415477083031c9e2fda10dc01901a22e945fd8b5b17de280c5f3817701e2000c146829117e22fdc0db834106060c343cb8bff0d921ad41ff815a80332e945fd8b5b17de15745018be701e2008c01480031db6006406a90550fa6034c5f9830308e611bc5fb8bf517fe2ff41d68eb11d0500665d28bfb08d62d6c5f78a0317ce05dc041806104261a74709821b17e6088400c8b45000b0014702421b94062f9c5ad8bef17ea2e945fd846b02ee084c04180610d3a384c2ae821b200e2fb2770cba517f611ac5018be702ee084c0418b5b17de15743da4edb974a2fec2358b5b17de15745018be702ee020c10982ff0f6a1f4e5d28bfb14062f9c07880230052000c06a80d308e611bc5ff87d317f939f62398e798a461442713ca0317ce020c0bb80f10426389a727c291052e2fcc5f89055105538d65018be7004600a40018ee101de2fdc73c830317dd2e962388eda908701cc00281f88d5b1ab433246b78d6e1b2c0db830303f1088682a855d207e088237ec0230052000c06a8e4e802b0054206421384ee210c600802f0dfa084c2b4820a84271bf41098bf304fa2e92421ceeb0df91eae4218bfc8dfb008c5f782891802000c23a8e7c86ef196c3008596861b0a24265855d1c6908363238beb02e20bfc06a80b717e6000c5fa830d17ee407c1cf83770dfa1a0c106904a8db70a4c72741879c2619920b6c4690f562fea001d05116b62fbc031816d0db62fdc0c3818d032a2fac5f48bff01ba020c0018bfb0f562fd41148ec317e62fe413d803f1c091eae23684652079000e36d8bf7031a2fa4041818717d603740ca8bff0322))) (q (q (ReplayFast.packedGroup 6 0x32c2055c6030c160c7a03cc4071a8d01b629e85370b0101ae7a68f770b2d01a6140882a8047168c2ee4011832a145a007c43b0b390036191845e80171824300831c80130a7c7cf400581c202ca001c0af0bae11ec2ce4001a0222fd4000827b04522fca000c00101da000c0028bfd00122802002ca0317ce276c2338465000900265018be70002276c235846901da0016600800f17fd000e808800514062f9c00080d5017a276c5a2800d0006002c5f681b3004619fc3698e2103f20bfc5fa801117e608ec5f88009075e2fac3d9808300d500264ed8b450006002c5f681b30002035405e8005004619fc71081f905fe1b4c0088bf304762fc40fd8a0317ce00247b981f702ee2fa2011c00b17da276c5a2803d00020354038400b84462fd2004ca0317ce000406a89db168a021404180ab17e22fa436e8e1a800b40445018be717ee05f400080d513b62cd45a24001801600045fd80b100d22ff4600800117f611c4001806d000a01e47c08bf10b0a2d6c5f781b7001207fc13d800d169a1b2436886d50e521c0411f85b3067e176c24a844d085e13740aa8022800b01a45fe8087000a00045fd80b18ab23eaa002c00903fe2d6c5f7827b13b62d1482a805f000901e65fb8471000606040b98bff17d63b4c6d78527103a145a034c0011401002682680791801001e2b38f9c800300040588a03001100060068003000e0bfc81b800102e22fac0a78bf4800f2d6c5f7814513b62d140ff827b03fa1b44380800120aa002c600800708322fe470b8bed00d22fac0a08be702fe2ffc2398daf1d36176c32385b480032d6c5f7814503fe09ec4ed8b4520aa0034001800902760bfc00041458aba0512004c009028b002c6004009828a15644ed8b4503fe2d6c5f78be704f64154001880108d6086c004882b09962fc45ff852308e60ec428b8f81103905160ff8b5b17de09ec4ed8b4520aa017c0058c010aba11ac3f98005800a1e6a099c5a70d2904be13c82b28217115c24a40c98ea616d2059c27f00e902a619783b2814b14dc2ab400b80222fcc5fa8079042e2fbc11180e9168a2fb401e827b017a00a45f590550bca11d432180a501662fec054800b0ab201cc2ea867f0b061b4c0a2823d17ce2fc43d99045010e2ff2059c567082209cc2c083cf0aad002e13d90550152101c0a28be70f6639bc00583bc815306cc13d905503f6388433f8e6e814b05b45ff800f028a2f9a03ccbf5209e00445f98bf5045a088c5a28bed04f600a45f585e508ea003424c852317fe05b40a28be7105e1ecc5fb808501062fc4035cfa517d100a607685e508ea3a82011c39517d100660ba8fa8802b03bc36d400f97d62d1405480b10166003c035801517de2fcc5fa801917ee1c6c17f8e1a803302a4058806b166a2fba007c0190006003c1498e8e80330034015801b005a023c5fe846317f6159c20b4015815202c4001806b17de1e0c417800905fe2fdc03c88370d0a0e7436181a30a360052007cbeb168a2fcc00784610006034c00c8bef004600a410680a51e5615a42eb40a588c2000c28b402997ee0e7c5a280a90166404c5f685690562361481d402397d62d1400c8bef08c2000c00786590a2e000c79585691d75006600780a9016202cc0018783105e0bfc5fb8837073a005428d8f2b03463aec36185591c65005632c84610a2d003e14e829f17de20bc5fb400d800600a4011803114062f9c5d28bfb002a2fa4084810b001a1184235846908c630045ff8bfd09d2112c221858f0c1a194c6d380c917d6333c14e8293053e2fbc5f98bf713b620bc5a2400d802a2fa45018be7042603c40118029000600645ff8221001a003c600815b0902034c0768e9117d620a45f9400f974a2fec0b08bef0aba00645ff800d025e08845018be70426008c014800f02e23c7c5f5400d844205845f78ba517f6280c5f38213044e02941478c010aba00345fb829717e22d34368871d1f5a27545fe8da517f10296068822102c22fbc00c8bff174a2fec5018be701e2029482a8bf31c6a0a4c146813318022fc4357855d030d0a3e110816117de280c5f3821301e20a7c14c8bf717e205f41818e86844f08840b08bef00322ffc00a8be914062f9c10980f109d22ff40438227051e300414f8bf702fa39d2147c227002a2fa400c8bff09d22ff426e822102c22fbc5d28bfb14062f9c109855d001a10c45fb8585052e2fc2113c0d1044200645ff8a0317ce03c4052905517e638d4149828d026630045f886a90e52089a110c16117de00645ff8ba517f6000c1109055025e2fcc06885231c6a0a4c146851118022fc42ae86651882089a110ca0317ce00645ff801517d2008c014822102e205f45f58bf71e3e149405e80d11d360e0c5a5422182c22fbc5d28bfb04422fdc1478291052e0a7c5f98bf1180202140db8c7a851f0a540ad828f18010a565018be7052a0bfc1108bf7174a2fec030821300ea1a0c186816117de00545f48a0317ce0184109802f10561e6c5f881b306aa3dc47b98bed1f36095c1ce8e0917e50c36203807920a10a561108bf700322ffc001829520823002110cba517f6280c5f3816117de0184109830304420a54600815b00ea1a0c365830d080e1004421901917d90c3610981610f6a2fba14ac22102c22fbc5d28bfb042615743da828f974a2fec0b08bef0aba) (ReplayFast.packedGroup 6 0x107e26c8893111e135c446849f1112107c44b84d11b9e325c39c889f0eb214742b784f5112a3ebc61f889889a30f7c290441f883e15fc44d441f89b2224c44784d7111a2224203849f05fe1a841eb83df07b62254445875b113e107c3bb90150c4e13d427b8be311221684136855f0a62226220fc627093e1c9439f87490ebe37dc26880f3083d14862b78894883f189c44484070a42107c72c84d093a33b646c7842e84871514121859892fb148c2484887900e383418e47d5811a1f521a9c18d06a520de5218a9307be2a7a3fcc0bb019e12620f1c1e3106e221a3e3c97d09fa25923d1c4f909ee2982373c1d3184917d632d80e913bd140e2a184410b3d116e28184ee818f3ce43d180c70eaa340a217c03b01ba01c220bc08504f201d20f2c0ef0931073e2178416808f073c47c8575008d073e37388f10bea234a023c45b116e234c02388b303ca185c311862b120221dc0e787c70dce23c23e3c8c50ff21ff41ef8c1b11be141432f865b053e0e3c66746e791a607943138b76839f234c0f2862711f2011c46288ff11660d8444e836310ce1fdc3fd81cf11cd1a866e7871f0835079602388c511a6127c0f28c051166011c46283df13a1079602388c511a6127c1b1886706ba2214168861511f21f74478824707ae3ecc0f245f58c4e011c462849f06c6219c1ae888505a21f7222dc047118a234c1b188670c2a1e8439f8c851165114e20e852d1c2910762968f64874318cc282865e864b01fc117404789aa011a169c43b1e390a9e1c68e10837b08fc2b64133894e13dc71b4047808e239c1b188670c2a1f1a048c57b11fd011e023870506c63ec4433404791ce10742b880470aea0d8c4338361113a0d7444288f111fe18544698c25039607540488703021e3fec46f84ab0eaa05b426382a7074204cc37c81bc854f1fe43fe836706d221dc1048cfd05a60c920dec2a3073e0d147658153046213c422d827482670d8444e819d033612dc33d835d110a0d8c43386150c8a1bec3fb87fb06c222742f185dd054e0e7c2d083451d9603d411881171f9a1a8409988fa81230d8c0de8866808f011c2ba88fe808f239c45b836310ce18541ae888506c2227433b87910f421cd432286fb033a066c25b82d10fee1b9c61281cb008e178c2ee82a3054e0e7c1a28ecb01ea08c408b82750d4202447918452883b23e420e836313aa219a20ec8e711a6276c469810f1166101c25584c707ae0d8c433861504ae17d447883ed116e37a46fc8721023210722fac36310ce185446984a5177e22dc47d8f4b09ea14742fa8d7e93b7239c46f84a709ee405445949d586ba2e1444247418e823f3a0e7c1cf13a315c447849c1931e27aa4c9c5c51e3925d600d8fa090f7022413a41bd8c2a06f2435c031004204a2434c5c71e390a6e055829b0d21078e41b886883b307640f18034906f20dc435889e90f3373435c486b86ea21aa421d01d1f9d20de1b6836910f120be5868b0f183a2c4a415c557014a0f4a143cf3b1fd90a0e14382831a4d20066c2820b053a3a8a3e9cfef09d51f0e4c989d08f67181430590588f57041482447a3821205a23cec7891e9e187e30f861913811e6e2978fda8f2f2b94582478f819e034406282e719fa0e4236ec11d024600d2169c13705a51b560b786dc801303b4004418183021b523c6c16f1e111e0e0ca90408ebb05c40984755886e3fca3a9c4632071104607784108e3703bc71d45418a823e3238cc0d71ed10cb61968f1082d7062c0b542e581ce3c82012c2e500491c1e309879c8e03143460946fd94aa29a427d8a6288ff165c2ce847f0f1d02c627480b080ab01546f646dd81b206820bbc1771f1d1b6e0d283b288b7014c1e2845b07f1042e237810a8dab0a2c73446d3831a3e02368c4e91b751b3e14c85931e5d025606d8e3101291a4630186908d93180430481fe889714b422545f38c1e37a47a787610be63d9235bcd0f0e0e3942356ccc11afd19b627d87c28ccb19dc3ac8fc919061472324c5a91f9117fe2858ef48beb1c8c3ae444b8896373a2ecc15309e117362038dd88b6b112c5ac45b384122e522d3c36d173916160c68166801311d400445019f76196a252c6110a5a36fc7b244a38bca1982225cb7f0a9510c61c68ffe885f10bc59585ad165d10be2d285a91651105e5968b330b462cc2208c47520b510062858eec87ff18443098a4c879f16742cb82990bad0ef629487c0875f0b4417943ad8536082a1cdc2d50d9d0de600786071e6d0d0e2d68caa86533a942ce43039a2a347c1818cbc861b331452883dd15290bbe0b881a0856714b431385fe85630b441774295895610ec18284c684db14dc00780a51dbe01441368322851f18c428385cd0cb50a360b18169031e13aa140c09104b61fb211fcef9081d08f602b8ed4847718c432f422d9d26197a114c36906ea2842113c4651f15088605b80c1035d086e11c8974842716247e28342839f18541ef8f3316de370460287c70bc61d6433681cf03aa128c252819d03360a9c335420d85ae356c62d409d81fa0592027c04f013907fe77c841283fb2b9458941fb806609341298299017107de21d8ee8808b011406c8f8902b106de2dc865c830f2f1c6f28b8882db0fbc263416185ae0ca40adc12105f9053e2fa8f44828b2b8c27d8afc816700c422140b1831e)) (q (ReplayFast.packedGroup 6 0x1e943d887c502ea1bd4376870b08da2adc1838e5b01c201a24c7c22502a108a64c78999131e08a44eb498f93820da44c789a88bbf177c78e4aff838a094a536c6111f8520767f58a6d10392a4e288822c8bb3108c2ec4993841e0542453c1b70cb62bfc54947cb8b8a14f44c98631114d1ee63e5865c85db0bb426b88ab0c221ee2540c2391e5129be086816d006929ae5368a6b1bb929b60ca8c63072129ae31686590f9603346594a659ece08b2528c311045d293626a81ae94970b4465b4a4787023fe44a24a458a1217543304a438a12197a51fc62d17c6386451f822c948310ec4c941bd8c0e182c0de4a3f819e175215ec2c90579252e2f48660857b0af42e08cda81cb0b0c4a540a181ca02823f2c34915251dde3f287768fab1f943ea475f8fca1d7a39cc7e50e7101563f2805483b31f940ec46dd8fca1b723c7c7e50f1d11fe3f2847e80131f9400446d38fca1b4a163c7e5058d0ca63f28328855b1f94156420d8fca0832504c7e51c5d279e3f28f7a93cb1f9478640158fca00524e9c7e513a527863f28cf493471f947a0494b8fca3a324a3c7e5199125163f28dea92771f946fe45c18fca170248bc7e51a25244e3f28d0292231f9466749038fca33f2454c7e5198d0b9e3f282e6914b1f947c042b78fca0ada444c7e51e3d217e3f28db8857b1f9415e41e18fca0782069c7e501a500d63f2803487ff1f946c3432d8b720914549865a85db228c1968b3507fe22ac3d08de90e7e1d8442f8577114a0bb4456487d965e16723dcc7b90f1222ca42cc5051e951ee63dc8a5e865b0d6c19648538a0a1b945b884ee865b0cb43eec57f06751d6624f86270a5a1c1a392cde3179107de2dc843b03ee410c0e38601052e06da2efcdbd0ad914762dc8e990cb6180c300863309da3dcc745445b9cf62a7a200c5b90a0a2a7c2c78e990c0618cc7458f730dc90cb645188b1065a2cd428e872508b60d8443e862d07fe22ac6f487611bbe10041af8853114a127c3ac85df10ca2d1c363475997b622ba200c40106be214c3ac83d71b9e40ac4a44759887631b222dcfd308b51c964588889166a0ffc64c885310fa2cd44558363114a127c5a9451f8472084a28ec3ff10b21474525851f09ea37ea28fc51d1206294228ec859166a147427a851f11420f843928a5d17561cf43b490250aee2a02392cc190eb20f8427a872512221cf43b490250aee29b228fc3ff1bf629aa28ec8a90a3a2cd47ea885910fa0ffc28f8a3f165a268c24f862b1b3a1f742978a431f5e291228fc51f14ba1c9452b451f87c2127c5d58ca30e7a1da428f90250e4a29b47d78a6e91532cd41ff88a914f1216628e8b35065a228c45588a1114a0f8431685050cbe0e145d5873d0e662164436cf0509dd216621184508a3b0ffc455851d14a2291c6f48ddf1756297228fcca3204a2d3228ec32d07fe240c27a85050cee1d6428f851d1495147e1ff88ab1bd2377c28f8a091756282a28fc87d166a22ac19689030a0a13d41ff8de91bbe19dc3c88759122228fc520851f10da0d9c1cf885892232eac28e8a5692072cd41ff88a99f762f8a436cf911bd2377c5d589111bd2377c5d5849f0aee0d8c5218b8b128920663f28631051e3e9a22dc7e50c5a14145a7848b070a3e9c6398f0508b51c961f08f610eb21e4428e8c9d0bb90bb624f8df71ede189c17687dc865b2cd42bf832c8dcf181430482db0c9b06dc6e98e8a84ab095432682970cb9145629e8dca867740bc459432d90320cb44f08a4d06be251c1b086e712250cb64588819166a0ffc5ad89e511520cb43928a6512961b9c48b432d867613641c08fd50d8e32cc28a821506591c9626c88ab094221b416a872513cd177e49d82d51206177c43248a986be2062392c8a5115213dc3158d9f0fba19dc21189930e49279e16a88530bbe22ba4f2c9e509b2278c7fd89e696b70d8440cc8a3166a206443e48a79b7a372a40cc8a707fe206445584a116a7217c1688577115a1f7431388a490330d8c40c88b0969b2a1c7d78a809033214c64c88888bbf14bc2ef8e7f1b3a168440c43af9bae0eba5a3c5a10bbd2d168178a66966b22cc1ff87b896671f947954aff852e071c57f8e7095273ba45498e8a965b0b445964b2f8c1a2bfe3018aff112e3bb2596c35f12892cae29e85c50b3d2c3e1f088f484db2c3c301826c961f10ec29b859d069e3cda136c7e51fca14dc587826c801f10ec0078f8509dd2c3e00783f104960d343af4b0d94a6292453d458f8a0a181c30084eb0b1e2a7a582c7e51d492bf62e28e76953f141432d4a958e9e32ec3c84a938a863c92534c5c51fd1298e19c83b294ab00fc06e902891fb23f431c4a118a622d72501c3b707c516d61ef852d0b69280624f870693b703dc4ed49eb89ba110a4edc4dd02b1275630584c692df14b402e496d8a62084a47ac61116e923a62558d889197165c2ce82991f0d1ece14b87b2913f0e1c0db489b91ae232c44cc4fd11d11f1e4b687c712dd096612c8c1e912f139423c8afe912703041ad83968b0f16942c3488b8c22184c564461f8c3a187a3bbcd87098d126e018849a8ebf183439cc4b3096200d228cc65d0a311c9626b88ad119e230424f872509ea2f8c2d0873911ee2dbc2be88ea8e7315e42dc88eb188623d2392cf4711c9148629b8869079d13462f386b90aad) (ReplayFast.packedGroup 6 0x46c0018c79160a08bc69f89d6968308a4554c7c30d422642001cd8518022fd414e800294eb15dc55449d781de0b2a401cb0514ea02345fa45159fda2d02224c449190e275c40140eb9b7a14542e384c7122e01345fc80eb18f604ec0a848018ae2029440085f3183a013469f822e9553049426d49ef955227ba5eccb9f1ab92f0e5cc8c9d1a092e5e6a58d2504ba30da149ca790526318c14e822e96d303445cb4aa9942a26bc48d882315512d961ef8b5e8abf3184594454d8a5a157c7b6854c96bf2b5c5f689f28ca30e4c48f86510f5f1ebc5b28b6895cf2b545678bc315b92ab61ef8ad6934b07a405247ef93fe2c9c4e789330fde2b22328c6770c8a1f2437d89a5155a194256cc543153b07ec5434a8b879e034460e4a79817a02fc2eb4a75815e2c142c880c31515283633b8dc10f9232524fac54319090a4e14982ca9373387c4db49a593ea26e248fc611123d222e54e8ae7156a329c57a47af95ba2d7c56c463994ea29e444589a519ba283208ccbd9023230da25fc7c3201e26441ef84bf0e7a1cfc3b487af1e8618e25cfccab197a2b225ced02f201e2e72566cde9173e32a24fecca51b82323c4fe83df0a5a2b3264ac9ff164628d45938cf31631266e183902f195631846544991992a266c1b6837113212ce661e84bc923f184c59c891f1589298e3008c848f2f37a43db8ddf1b16298c3cb8b5111e532a656b8aa919522bda5cec9ff139e2c7c16a8b9c998f32ac662cf6f1f2e2ca2660c59d0532165a65ec3db07be2a8a655c3dd07be2a5a3f7c7ef163d2e764ff8e7f1265183e65589248be7029448b88ca829f183c33b87a70be618e47a8814f159517ce2f986a11ea22a625a0c1fd0a1e2d044698901173a237a65dc0cd0176318a659c6071fea0ffa658c4c11ac532ae56b8e7f13e5328e057902f201e073c6b14c9d8832341a64ccdc10f852df60688b7c983f0b6448981fb183d323e3088e3c990b34242cb406b922e34240354c8380622c6a63dc0cd01760b2a2dbc0cd017609342db8599041638ec1174c6385963f4262dc807045d31067de8f6f165130fe61e8ca0983f18245438912983b09340014c198b52380258dc4411fd92c0670f88c495cb08441504a8b8a862fd46e185d6950f10e42ce4a7f843e0eca53bc5a316351e5e5638fcf160107f657281fd0f2e13dc57d49fd94ee29fc5438e3f151524c649889fd13992a865508ac693fb2c9456389fd1639304e11c8884980331e45824bff9b82211a5fec03107f52fee1ef8c9697f315a411745d180b20fe2260c5d109812fde0528580935b029448b8ed08007000c2cc49ab935626b214cc29904992fd62cc859b011e2c125f9c05707f52fc606b80dd182d2fbe6a88d4f08322f02539cf9d07a9173631585cc8f4704fc19046fd8c6a3a0230cc6190dfa1e8c5394a8f807600e400045d18ba22a3a0d1c0dd034527c67698f9d17c5247e4f88239123d2d9e2be82ec951f2d9c5474bed847224922a8c3df0aa22d625b7cb6f1906405a350c3df0bf3184c3cf8c050ed217e42a544c189822a2a17cc3db0d41077e17c8ffd07da34645cd80510eee077c19143a1948618cc1d08505153e21b423d844510a62fae018816287430e1c1d04be98c662a7a153ca43054e24424f0cf79055a27825f3c29d0cb92f6e7fe82f91ea6047409189a2979307a47b18b5283c33ff409281e096a70cd47ac4a7d85ba0b6c2ab83e907e200d2523c8b91182101c4514a1d8a0a3fa2508c3ed1ebd07861f68a11095207842634a1987d6244a4ecc2390b5a32e23c3cb1d162a1e1c590490d921a287450c821b13b128467a98ffd16a60be24e5c9cd1392272c50889ba86f70dec52343d188f20f42510c6051441222e1768a7c8f67183c445435186a21eca3d5c3130f5512a62568cca81f303e425444098c2237a20a7c5ed029d055e07b8408805705e40ab402580560092159c61105650a061518280978f038482346738c2a19ca508c62714212e4630181bc9443182c5c886e493af033c4eb44af8c1612bc25688a905f926ae1ef89aa93db0f7c1ee89ec9127030c449416d8c16332c16d811f02da244a4facad913ea28844118926868f0b541a348d19b9e234258dc5a516352efe30386090c0204345d5c1930322197a5d2c4df13a126560af84f091db26544764aeb8a1a3cfa0a2c14509f22baa28fc2d50a3d1f4e30087d283c312bc0f04b918a0a0d4c32f415d8e7205742784aa187b62a824fec7ef13f92e2e0668c628fa7181c28287d3153d2df605f82ca96e30e3c8194b5d9d463b442e48442875f0ebc6f44b5b871a170c7ff41dd83d6077401a4b538a7214ec08f4b4d834e05425a3c48f090e3bc259ac13906352cbe246848501a52cb605f80cf035d2b0e6ea80fe948718cc1c78a4294c72bbc6fb8ac294af00cc12641c7838e166a161c4930f820b0a4ebcf5f1eae0c3a4e0c0bb191d26a6255860c824f0e34069411f824e047a4ccc517031e13c23e2c48f01a51e9625587a48f63065406947899faa1204363432f8f1225a208fc11f006906b60d6832b05870b0c1d9420d8c6a082419782e30dea0832171c2e31b411e966278eae84270d9c10946f583ce0582183c30711651bb60d58a628c7b11042cb46198dfa13e427e8a56860f3d441768f93135101a61ba82d50c3233bc31e8b910f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc06084af02da0bf430681db115214ac2a381e302ba143c0e583d7042217941108c7711f207f469d42218f4e1eb43b287230a9e106c466840711d503067dc822102a101a66e3806880d7000c092857b06c60d6c1af80c112ea3b0479d84af09aa135c1f985750c6e08a430482f500d6232c260804d097e0542260cb2d1d363c1c1879000897f16dc09d43f39e760e4c8178449201e1452060c12506be01a405080b701823ee4526898e8453279c17e4027860e009c1c98d5d0c720c1a013c9910f860f7c0134203a05e1ff20e1c5750005053e05084c703b6079c659407b8a8a200a02dcd3f0595000e1af835b0726000c02d807b04520fcc0a787ef038615f41b1835b09a60fd410182fd03ce081a101c36306b6182c30286090405053e1f9835f06b601ec114805b06c60c1c0f4814f205e2a242608a831232269c4f485310a3d0fce00184d906be0d6c03d822900b60e4c1b1830703d2029481780af0982283c48c8a8d16861e5203dc05b00f607a4001820f89b21602103ced510e60fd2101c4571195070e2be836306b6134c0e183f482332e5c08c407b8006136402d835f06b60e4c03d814f194507ee1f98a18829f0d8c1ad81fb0a6e053c17e860b0c0a0b6c16e8800829f07ec29b805b029e3d3423a83ce829f015c0a783c508ae0fda0fdc05b0b01070e56c8bf2829f016c03685811fea0fcc1f5891305fa130c67b407b80b60d7c1ad839300f640bc05781cf201e35d42c085570c1214e417e814f082635e20a7c41902922f7a083c9a30aad01ee02d89a50b01016e2bb805b0ae20c1a02dc35f00b640bc2bb836306b6041c0e581e900f61ecc0a783d703f623ea0a7c35f06b60d8c2bb805b020e072c0f4807b0386079c0a7800c83871ecc8178b9f1b822e720a7c10706be0d6c1b1857700b6072c0f4807b084640bc47d88f1029e2d945a4414fa05e403c6e08b1f1646161c59341078aee016c8178571020e0f5c47d8c6111e1041e2b8857700f61ecc1af835b00b640bc8078363029e041c2bb807b06be0d6c817900f072615c42bb836302420c8c22f8bd8820f15c42bb807b06be0d6c02d8363020e0bf416687b3205e070a083c1490ae215dc03d87b306be0d6c02d902f201e0d8c083814f85fa0b3447d88f1180e183a083c08f084601ec2b8835f0aee0d6c02d902f06c6043c17b811b02420ab4083814f0eaa00d410181c91a8a08ba0a7c7b311f623c45a487a116be1cfc61e8c02820f1ecc4cd8b9c8143275417e4069895e131a02dc00306b60d8c6a9853d00b60bec2108069153a10d4454848b0142081c10780d3026a2d32050c05b044a0d6c00185770ae20c1c03d805b05ea354c1b184210a7a0bec0348a9d115210d40508603020e06f40a88b4d0b8e24ea050c53d0c1a185c7a788f10d422312034cf6708de125474b80e902a23c3c09d8ff10a4600c47d1405b86b614f46a98363029e0bf43058605119601a460f843b00fa369402d406986b60d8c29e814f05fa181416d857100f60d7c2bb83070b0615641c983f5155212fc0348d3901420a642ef4069860e01a45cf44bf8a7a201c2b4859880d30d6c29e86050ab2177c30f85a100d223f4550406987ba27b41ef89ab142601a454c40a19a4a352c328902d0142355a0a7c35f06b614f46a98363029e2a7408d8121006a150410189d7029208ba0a7c35f06b615dc2b8830700f6043c25f839307ea053c6ae4651972e1dcc6a5414f8aee15c4183810f029e2e7a31cc79d173d108629e88691f32167203dc4d500070d7c1ad83630006072c0ed81e900f6094c328857709ae10844fe8393123e02bc49886390f3e19dc3ba87c91ac629dc4e5878714611fbe0578cb08ca30d8c00181e900f60d6c0ed825306be40bc0e58393060e403c328891f0fde1e7c6e087691f7a2ab2328c00303d20d6c0ed835f18f2079c17d81cb0eee0f5c817900f1b822c9c5858af319c219b20fdccaf173901ee248800305ea079c0f481db06c60d6c1af807b03f6194476a887387f6180454e483f86463b7a328c1cb06463c6405e8c1d0a56323c45f88eb11e621cc44a88ef0c263372210c2290f8626441ef8c9883f7000c248807b03d2135c2c0415d88763d2c0ae8efe80f7076c1ad83630aee14f466084db18f2079c0ed82fb08ae1dda011c3f91e76245c2a18a8a8007124463c800305fa182453e807b00060bf4166849118f205b40fd80af0c0a182c1ad836315fe0d7c1c98b41123e1944037866704560864150883f07ae37a433b87210f22108445788b1004622b241fc45f0ff203a4504465180060bf4166849118f205b403d81fb06be0d8c16e82db19760a4e09d815104a32cb474f41fb86b60d7c81783630aee15c418387b303871fbc80786a10c1d01ee00182fd05b618242488c7906c60d6c1af8c1f00f6070c1498c1d0b3234fc62d41c3892231e400182fd02da15dc26d407b8cce013403d8f1880b710ec75a805a8007049441f8a7500060d6c092810f09220d7c1c983631682070c1eb8bf30eaa07ec328891f1bd2377c25e84a1093e2b8c5ba8ae0838712441b181c30cce01fc5d0845e83870d7c1ad8a75024a000c1b18b410b02048417b849107260c8c22f842308de12640f280bd045e094410581c3123e043c320860d093a19dc65087910f5e17745734003829229d41af83630242) (q (ReplayFast.packedGroup 6 0x6da1e2c3f301420f1421e863311fa0b5c08d812502420cd48178821160a1d7c2c3c2010f4510f61e280a102360494090833506be161c2dc8fbf087a2fd431e8b051b0a09243ba85968b0f0f14050812506be136c261c505098613b43018a18878b0284092902f023604841e2864d05ae18cc41085868c9b0284090812502360f1419a8772888b1e845ba873508a22a9a1e2c9a5141e31f445340a18c9a028416b86330dea0cd47aa81db088a072c1b18b53110e40bc0ff8ed507e60bb45cf89d5078917363198a43201a1f12222cb53066a40bc26b87fd0451028605083f38afe17320fdca35163e27fc4e790031265028632680a103f6009c26d83350c9a02840fd902f004e0bb45cf83f506c60d7c2828fd314420bf40e581db03ce345c39c84eb08460f2c1e28cc70ec61dac722873508a227ba1e2cb1f13fe24cc5798b190472101c6a640278956009c7af41fb83d22d4c30586050c120b742ab8fed078a1114643847b0cb50286326835f06c640bc0fd857f0af60284478889d056630f45248c0483f719341b1902f03f60fcc2e6c4d909210fce4d388fe83f702841b1864d06be40bc2be81e916a61814304855707ae227447f83f314ca13d40fd43f3950624645298a890b460fca0fdc87711f2234c2e688c4814319341af833506c640bc26b87fd014225d447840a183d22d4c0fd80a08c9b0cd41b1835f0c9a23f4373887d115e15fc3c348af8c9a21f419a8f550422076c37a863305ae0b8c740860f0c7a0e3c75d808f10d921f619a864d06c623f43738f550dea0b5c30f8f990c66130410882ed05c62fd42d088ae9043209c4258821161e211a373c6f50c660b5c37383f913511b9e16b887c8c9b19342bf86e7092122be4578611147a0c343508b75159d28f63088fc8915f22bc490c613117d22be33b87910bba23ba326c6e70c9a136a02dc36306be0bf4302860905b626b44fe805b045d1b9e19a84d90dce19341b187738b0210f43b946e78c9a0d8c1af857d0a6e26945a988af09b5193619a836309ae28f437384ab19063f2c7af8ec11e7622a432685808dcf0cd451e836310fa1b9c26b8a3d0b0121f61b182fd03b6079c526892110fa0fe6303854307f2131a526c6030c02131c79d89170b3a165c2e58f98947b26947f281fb16a5286e7b584a3831a128a50cc50514c9284e30889ca941f26945ae83c51da127f605d80bf152527d681789ed987e23124f4c5090a0e39e24bac97505d90ace4db8abb15662b4456489f313ae311416a86fb0565275e4db8ad7124a208c4f949d58c222b324e5cdbf198926b610583ad17cd26ae3008e8a934f217447d88f919a223c24cdc3691215030e01a80c31ff21ee24c7c5090721157e47a855e92eb1844322879f0df61da449dc9ef1eca10742978b288d371a6c706865c92630e443dc4921849a374c06680d10b961464331491f8b32166c2a184429227059c0c6818f0cbd2436771865a921338945cd48fd83d20c9c7aa89a500ae0d6c092811b18fa16dc4d642eb878e0baa457c60b0c0a232c1e28a2108863e0c067822c914f245c12685cb1e991d3e01a88a904021d3a44ac1251eaa076c25486f505ae0d7c1ff88a9026e366c2468b4b131d161644987390fdd0436348810d0b0a0c6a439c3f91e76245c4fa486983ce076c1af82970e721fbc67d860e8ca30b5c1908e670ca12166016880387f6371a400cb05153a00d22dbc8071ba634ac2db831a8bbf0a5c58285df0c060c14220843f006a08040e482490fde0c6c09e8139058e08ba3f7cb8f147a13b214bc2971fe90ca601a8441065118f65fa808d160a18f401a443d8386076c1af843c8f3b16e424484850f3a3a2c30081b71d6e196a3cecf991ba603342888e98887b16e43c387ad09821e7430089f51d1610f47cc80cd1cf2374c33047ad8912136a3cec4c11a22298a3c3c40109b51dd67df851d087e1434163832501a51dce1ad85b90c9a007c01782db17ea0bf440381490e9f17ac117464d86b616e432682fd0242052408d8bf5100e0aec126464d8c0a1824326465185ae0c741af8f5506b639742e3463998f6351472e800b0391187e319838d040a0c72307c1db0e722c6c45445df8ebe08045b181c88b0f2c142c3860d006636da2e3c3210b6f04f41174587960a00d45e285970b3a172c1264229895e1ddc3068dd5045115a65da83048a9f3f2c4d48f5f1baa279a2a0cbc5001914e631983ff0eee279c09b8d9b063e0e3c0b3451f921a286a28ac7af0e9e24244908cf3124d0a5e3038db0823f18c42e2853d1fd2326c08f85090ada0e446de82971655047e4038fc081d712ac6418fcb03860d7c318853d13520b6c16e811f1fda22a407544c39ece3daa260c5b9114d003e282858f10b2003c60844bf9d8a35da224cb1f15462c645938d4316050fce3098794850f3edc649422195ae24944f989b71046287a0fec0d10415070e19a8002818314f42ef406b8a4614a40cb8910804f11241434003800615ec00180c1091201ac1fa80030afe070c1af835b004d0306001857f0181078e1af82fd0c16181430482db05ba2a747fa88cb006a10d403e85b7058e08bc6c28d590415057601989f48183136c035c0030afe135403581250182057411282fc82bb080c0b640c186be0d6c00181250af60c1c035806907de12a41c981c30a26) (ReplayFast.packedGroup 6 0x1d846c58c411929030e2c080b3024a40bc4d283d7021e2c02059c07b0186070a03dc36301660cd40a282d70c66000c03d812504421d542ff82fb050e046c090830d10b20b1c01a82010b8d088619a807b028a02cc0018221024a0a1c08d812105b90c363198b7085bb18cc16b885905673b54159854100690ace0198908850f15ec03d422185ae187c3198fbf036e04f61c78b2e81670cd40a282d70c66000c03d8f550af6076c0f3813d016506467df8b2e827b07dc3aa854f0a8e21643af40b3828a0cd47aa81db00f6000c3ce80b3027a136a059c633205e1ff40594145828a064426d42058f6627cc4db8a1f16be12fa0f1d02f187a23c461482ec8323000c03d833503c20494034819103ee3f2c0b682fd03b6345c2a7848d090a115c5758f3f165e1704163865715c90646001833500f6049403483d703c240bc0c887fd205e000c0b682fd0396284c47841918006078c0ed879c828b01ec09ec489000501ee1b1807a81f72494350893280f701ec19a8633205e04f407d810f024a0514418873b104d051608d80030eaa1bd416b8587006904f607d812500f618cc08d8581023340bc37a82d706be07a405181190a6e268c42688051096204c143884e82330bac2ab40fb80f6030e16b8b530b0102863a58d8080f716041af8003205e07a40f0807b021e048408d80a1018603ec63c89a30aae0f5c70f89b913e62b4450f8adb15ae2d7c1b482d50b4625b207dc11b024214147e989a30aae115c182886d09de180c0c6865e8187003c26d40a1800607841af81e9205e01ec090811b0142155c6e389a28143043c1eb80a3014237a43228ddf0df62ce411040a187ae23fc42e80a3021e0284512873b143d028e30988c4814337a432287951bbe1bec2d08ea30462270c62284bd13f221ba03dc00303d22d4c5e4860b0c0a182416d82dd07d20fc42f980c2804738642ea400386b60cd40508003014618bc2be807b05ae008c07d811903b6079c26c8d410e7215a43af411980f60cd40508003014618bc16b802301f60d7c3288201040a1bd409f8585063d03ee001862f05ae0d7c7aa81db03ce08441e283210c1a3c3c1e94023866a0284051807b00460bec001862f0afe0b5c1b1835f0ca208140a786070fde04fc18f402380f60cd4050800305ae028c317857d06be3d5401181cb03b6079c10883c506420c74306812b1e1e0d9c29584ed09ea323c47980fb1c82184c2f8864f155d03ee311862115dd028e050902f00f60cd40018145032205843d983290146072c18640a386520acc087902f028a0cd4050800300f606440b083f506c61bd405182d706be100c1008205037e1614202831f11e23c3c09e83d302321d7c30680fb104e127465644058c060c1421188f102c21ecc2224403866a0284001902f00f605140c8816105661ecc3288603060a108c22288f086530acc08d902f066a0284001836300f605140c886f506be10140e581db080618f42d085bd1f320ca4418881b1096211c2e984070a991016159811b066a0284001807b028a064437a835f05ae177c2c043f3827a0c6a159d02f066a0284001807b028a06443d9816106be3d540e5840305660c321e2c73911262772186c9cb11e10ace0018f5503b61bd416b835f052e183c39c8d9b026e0acc3008d951b320b8a159c003052e3d5437a860f026e08440018869063616f43f5859883231bd416b81e916a6046c32684c31ded051603d83350142000c16b812500462d4c01341078c262d7c59e40b385ae3d540ed81e903ce08a203dc3350142000c159857f00f602cc0c884d90afa0fd4317810f05ae04fc18f8367078a0fcc08386770f2e1f241868b51028a32fc20243f391161cec56587af147a2b721e2c0af1ad6387c3d742b3a05e0644059810f13d9064609280b281f72cc451d836d140902ce19a80a100060b5c1af8f55016615fc317821106420c7468581911e060e5a059c07b066a02840018f5503d20d7c81780fb039602cc0b0cb9f161903ee19a80a1000601ec7aa902f0ffa07a40f381db03960d7c3bb83d70167284c1e2844880f702cc17d83350142000c0b083350142000c05982d706c60d7c159857f0c5e1944102814f00f603ec18f8f67072d0ace19a80a100060d8c47e82b30166043c1af82d7205e1ecc2d386e702362c1439a85b7006a32145fa8bc50b42185c1f98b9f16011cd60a4800300660d7c81787b30b4e046c3a746e7866a0284001836311fa16022d3c851101e204c41885a7107102ce19a80a100060d8c7aa835f205e23f415982d703ce02cc0e585cd916623c45cf8dc0816718bc1088321063a1fac0c8839701a20a7c5fa80b30b35100e3d986770f3e28343e4876908063dbc64a43f394f62a4452f8a670c2213f432543c593422c9a159c0a1024a008a0a7c201040a3072011c33500060d8c47e8f5503b6079c0a78873004502861f980a0820f184449040a186c6028409284db020e02841e28125066a40bc1af857b05660b5c30f87fd0b990ace176810f056614142438a1b10a50ace5cf889d11e20acc61e84bd0e7a1cdc3b48e451275041e0508125020e136a326c82b0aae022c4d144c38c0618042ab830518fa245a083c0a1205e130c3fe863305ae046c09281211dee16040f4810689870d7c0508125021e130c4fa43c586c60f1221ec5b9121a))) (q (ReplayFast.packedGroup 6 0x18e431e857f14bd18f61b686b7170614fc33e8ddb0cf203840ba82850b522ee231cca0b0c6a278c16885f314b640840e98361122918d62a482ed14c218e452f8c0f0c6918e62bf854905da29841ac8a0b0be6296c52e85a9152a18d61ae89148c3f000c4a4460f86621e122f9c57714be15c41768a611ca21e9c0018fb112910f6607983d88be30b9c1ab45df951e01c20f0c4db03c2143a2e9c065010e118c03a45c784f620d22dbcbd317aa137c5c645a78372000c0f742219da208847cc458783a6000c49e405180a220b22c2c0bd01760e4220bc0db082d004e3538671099611a400983008adb37244ef4569803a2ff22afc0bd1dc9153e6178b55083230b22a6c05f00ca2f422a0c46d08d635ba29dcc8d16d6106464545398822251a295ced31f3a196a290cb9902ce305a28fc38706c9145623a85d6898700bc00e81ee897f34c42348d3485371854686402380462f8a104c4f9041102ae14d80aa897b076413a44b5844a155a257ced30796104c1e684ea88ff14c46f840b98ae202e21ffc14f0d2102e629b83ed17b631d40f583ff0eee02e436e447788ee11fa229c1ef1e623132224c5a916411116309861512b10b4e2d082d2880b10d423a81c68807184432443f393820ec21f0c3dd0d5a10721e9c49f18850c8e028832287a3127c3138706878b188420384fb1bb10e6e0e98550872f36f4761845e85b3152441b83e105b10d8e25680b8866f380c22f433587021e2452180e50dd90cb600d885881730f9c05c843914e50ca61c78b3481570e5c0554327811a21ea18ec04d07f50c36255850b1bdd0c1e1c28383128a274c3008f1685fb14b433942fb9c8a0d1a104c4fb1191030631985c50412030217ac633113d0ba63198a430b723efc5ad8b330cb501a657e806885bb14b466b42d987ba293a16bc0e90929031e16c80c6857b181c1e842b38a862a1a156c08b0f890a9e2548a6e850f017c52a42558c223f6a07cc06101f109160018eae84531844229422181a21482063c08b018d0836311866c808b05bc022420786721b6a0d4c1a9076508165f58bb283f72eec32d41e98ef616220f3c5c51935078e1748bc483c3052c7af41df8dba3d7a0edc8970b2d070e2cb88970cc506f60688dfe837703fc268400b842a002a054c1ab01510696295839a83070af4284894a82db06940d480ea82cf1a7c773415b831e034a0a2c5c51d4503ae7f280ea824f0e3c093412588ea11cc330411b8b7218f208cc11b024200d2086c24513560cb2083c1bb1df903ae2e585c901a502ce73f87ff1be1028e0e2825480f70e0c708405b9422077a013c0cd019e0e14522400386b6000c2bb800306be0cd4086802700f6041c26d800309563f2c106402786c60d7c01380b3205e016c3d981fb040a1a841834027820e04947af83d7205e0cd41b18fcb00b603ac013816d05fa072c05140eb820e0cd4001857501d5041e19a800306be041c086c1c305ae18d41048c0b0dfa04e44498397041a034414f81bc820f041c03d84da820f041c37a82d7066a40bc0928f5503b61ff429c410786c640bc083835f0166016c0f18204820f40bc3fe807b024a0d7c001881d020e05b42484107824a0cd4257807b000618c41af82fd0c1a079c1568913177e08b4239851081671f2c001407b866a000c1af807b05ae18d4104831d01661bd417181070ca2224c0ed873913c1041e7e98be9054e17141d040b38006041c2ba80b2820f0d7c061d02f113902ce03d833506c6000c31a82d70412135417186f50ae240bc3d982090c6a1ff44f082ad096a0f342b685a111fe1e5451e893281473704478407b8006070c1b1902f06be15c426a889d0f661f2c32286fb1bd21d840fd89d711f63f9c17640698b8a3f345348c9b0482263a02dc57100070d6c059805b00d20cdc06183630c5e0b5c2bf857d0006028c03d86f5023604fc190820118f20acc3aa8034814701a419b862f0afe0b5c1b1857d00063d540ed81e718f208a476a85410145030e02d806906be070c2bf862d147e030c083850d126202f41d8410794d628fa061c35f00d2016c0e1857f0a4628fa059c4d900d1016e001805b06c62b64034862f05ae0cdc2be807b0dea081c6e380a31eaa046c09f8ce51001028e10882e3115101ee26b806880b70d8c03481c30c5a15fc001833709b231e403d860b0c120bdc17a8c1f119601f421d805a80f7070c034833709b2135c316857f0afa000c1af807b03ce056a03dc20700f620fc4fe407b81363c62034c35b00d2000c3d680a280d3030c17d80b300f6070c193800300d20f5c26a807b038640bc00181e101460c9c44a855f108d030e03d81c3064e04947aa40b3824a000c051807b03860b5c19383631eaa076c0f38cb3016610ec79b8c8504223c3c72640b380f6070c1938f5503b6079c659800300d20f5c0e581e106c60b5c81780b317fe2002059cd9b026e059c0c189930219028e03d902f01860d7c11080a3039607a40a240a38b0201ec0e18221016640bc06181cf015e0d8c16b832700060d7c05187550236048408c8253006a041c40288130f2a213a08cc2010a7618e40e4822f1c1a0fca051c07b03860884059810f205e030c1b1835f02360464300855707ae028c6f487b70f3e377c6c587790cf62ce428f851515b5088600181e10b0105163d98de90f6e) (q (ReplayFast.packedGroup 6 0x2c628d80b10a5233e2058c08108d2019401c8c6f000e05d406c8ebd034209dc3608a090d56062c66184cb19bd027601c8c6f0082020423480650a3603d40bd852919f2036436a8b3f1d7a1afc12b82770d6a056475384dd067e08d46888a571a4d0026003808d10be34d401c8c6f001211d467c86d301c205d467384df03423cf476c404f8996010a01ec18d06963daa01cc119007a00e469784c507860e5c7034039809e02c40a48bb1007a308401c80d70a3614a42918cf91a6a05d40908d3308ca0ee422781c719ce07240d1809d02e61caa04ec39d01fa34cc215842d09ba05a404e818d1a5a0e7c694871b069e20ea0e4c6c102e71a0c77341219b7a0462027c257016205245d8803d184200e428d85290a4633e469a8175167d00f600380b102922ec4701804f0242345401e85290a46116467c8d351a6609c413780dd02ea11940438d291a4e09e47354121800e3b3208ccd310162148c69a813f09b2330c2658103a05e234a07bcd3704fe34a2063c71901ae3bba058c0b1028e33e2058c149059a072406380b1108a09cc15240c7839234bc003844d009e0b6c61040b1827e330c16685f302922ec406e81c91a5e031c05888a0818f18b417685490ade409c29583b71a6102c60e48d2f01620edc11940b1820604840a48bb1039234bc01f80dd00e61a04387867f0e1a043c1f1849f09761cdc3a180b11a6236f469980f719ce031c08c861908ca1b1208ccd311a6a3b4c412856481ef1c343538e23044e18ac26640b182922ec40e48d2f007e0374039867f0e1a040c16680131a6a402426e87531a8234cc058843719ce046404180f703620a1a081c00702922ec406e81c91a5e00fc166810310d604fc66181711b4634c442283b700e617cc33f868109961acc3878d3513be11341f2854905da3bfc804818f02e50b6e003844d089e327c2af8a091a650b3608184da854b07240038da91089096e2268ec68393040c00384db05ee07242bc83b083930a9417b83e908ae040c00384db04b6015c1eb810f1a6a15542b785790c82154c24c87f908ea0cac6e18d3717c61ebc16682eb039213bc1a78f6a859b182c16682db09d630543e342f78206136c12d805717e619041e382f702510a9608184db07ea15e4248425b820615a426d86410aa603fa119cd31077208ca081c00704b6131476389df1a6234d40a488450be6132c081425b889a096a139c5731f55096e2628d2f02922ec425b8007028e33e412d884508e221247d5425b81ba00fc03986810e1e280c1f18d31076a368a119cdbd1a6505ce4ed8ce681ab1e3467340b79c3a38e204cc1710087050c661400781ce03a46108bb11dce02dc69b80e9176203b467c80e7184203bc69480d5017e02f433f86810d061c34345837f02e60a9463780071a6a010c7618d2f0bca159c13983cb0baa0ed46998583089e119421640439762017c01c8845097e131402b84171a4e010c74a8d14808708cc2aa844d0b4e095c04c4007976200e42918007108a015c2f28491089a010c04c8d1504ae096c2aa85a71a4d0dfe05b8d3701d22ec40768cf901ce30840778d2901aa05cc1528c6f000e0dfa152c6850d861a04345867f00be2cdc3e88e430342067c7598d1504ae0a9469386cf1bf60064699417382ea05cc69a87831a590dfe69886850d8602dc69b80e91762017c0768cf901ce30840778d2901aa0dfc25f87831d1234b21bfc67f01022f1c69687831a6a004c081c13f198502de0748bb101ce308401c80d506fe0ea44228073075234c423581031a6a03bc694827f01d22ec402f80e7184202040768cf901aa19fc05b869502de339a1d4c1031a6a0dfc69780ef1a5209fc0748bb100be039c610803901da33e46de8d3308ce113c6248ce7016e3b9a081c0ef1a5209fc0748bb101ce308401c808101da33e406a846d02ea39aa05bc6810d1619fc1bf8d2f01de34a413f80e91762017c0738c21007202040768cf901aa02dc5e386951a5a05c466181030752113c76b8d3286ab0d5469343a98132096c7d28d26816f02ec05e80b708d6119c6988d331b5613a44888dc886ff3b0c698846b01de34a413f80e91762039c61080390102035473580ed19f205d40b9816f02e234d46968ce71986148c7ba89c1070e3c3a1bec8a50faa1462195c43508ea3d3218cd02f11f103ae2eb80eb0ba90b5e2688150857315f4154d02f008d08ce2aa83f4839b13a479240b58d1e119404380d91c8602d40cf81cd04660aa46c841c78772113c1138ba3012d06b623987b0829f184422240a984562f5c2ae8215176101b626e850e80171364101836100160dfc1be838106560d6403680a9038e11d4069807f091e29e42108bf880db053c005831906fe02a41958313178a04dc18b84d906fa2d1c237891105ae110c117806d1352072c0ee902f0b99053e005837f03560cac1b0837d0702000c1ac846f1222282403f848f02a213544be8f6b10d6110c27686071b1a0ffa054c3a900170cac1ac81ad06c202a416282b900160cd40a78139002a28240e3400b811a023c005859c829f0cac1ac8b951b2a16cc0a7461f970e1c0a2f9c61f0be6296c31a863b14bd18d631a857d14b118d62f98a5b0a920bb453087bb0c6a278c31c864d0c7a2972326c36d0c2a306231ec815102e17cc52d854905da29843dd863513c6) (ReplayFast.packedGroup 6 0x27e06e80e1034100b60208d2f008634cc01c8c6f005a033c0c58c9f198603cc04c8c21013e03740708bb11a520afc333409f807231bc0798061089a00240218d33008234bc1dc802b08ca05d427a80871c561a5c26587291a6210ac6d1841509ee13f42548feb1581012e2b984da805b010401688bd009603840ce8d29058a2232025c041005a07244518009008634cc69783b9007231bc024802b08ca05d4043800700ea1a5c3528729022e03c40798165198613740a1842b04b62112016c03911d2131a009c4ff1db100260098bb10012001c0228d311b4609dc238802d01a6010c69981430096339c058818d184234b413e82831cc234a2025c013176200ac00481431986029c0218d33008234bc1dc803918de137c0ab8ed90e5a1acc11386bd089a05640264045809e00aa009c06f0082010c009884508e210542b3856b1a6e3c7411f828b050a34b41a88d26802701040378277007234bc0158199000e004c69884711b4600b4069804b02a1004e01c8c6f0092029c039867f04ee010c6998465000e3c6c009855919860114694804b013e11d42f4851501d60bb204fcd370b560274458404b808634cc0c58f0b01a90026053803918de01046978049008634cc0048cc300962ec404f8d31108a05da04fc277000e11c46d18415005a3bc46968567051634da025c00919860614022c00704fa09e413f8d2d1a4e34dc0468eaa801302b413b80431a66010469783b9007231bc024802b08ca05d404380f31c723b24354872901522ec40228c21009634a404e80088097012c0d880431a66087468a81b51a4e09a404f824f089a160c2164009808634cc003827d04f209fc6968d271a6e002423a851b093102a66e28685023102762f585e501ed0106015803918de027466180411c72371434280a9085e2ec2054c09d198600e4637802b008238e435586c10152029c177851b008634cc003804518421174680849109260afc23a80f6815300ac04e8cc3008200e463780f3008634cc2328175010e38ac41480dd034101062658040813b010c699802b08ca05d4043803918de050c5d8803b01ba0274673818b015213740b58e6b0116001c13b80d308ea34dc145828506aa34b2054cec31a62050c5d8809d19ce062c04580dd007231bc01d80431a6600ac2328175010e001c2178e6b0cfe1a1413b870d0d86034c3a9815908ea113469b849104fe17ac694409d976200e463780431a662e940154099889e0efa015c0a91a6a010c699809d1a620eec2318065010e00e4637800708e6148c2498499089a00ac42280990bd617946948d3701c209fc34b87290d1610b4349883b1842012c137809a805734d42398523000e124c24c844d008634cc04e8d310776118c01c8c6f08ba308406c86930d1a1a2435286ab0e1a10b405b8099028607cc66180b11c7213240158de70ce902de02185eb0bca045441d80590aaa09ac2d340a99a6a00e46378007015202dc5d8803b01ba01cc340868b08e6148c249844d08ba048205bc0070152050c66180431a660274698846308e6148c249844d08ba308406c80b10fce00aa054c0431a66027469883bb08c634bc063840b0a4602dc06e80e11a52104405440b7808634cc04e8d3108c60eec6978523016e1afc3548681007231bc0248065010e001c0398bb101321a5c13b8143198603cc09681a3011206b4696836f033d068e00384730086148c22f8492818f010c699809d1a620eec23187150a4602de3878729007231bc02480431a66001c2398493089a10ac1f284dd0a920bb4287409d800e027205ac9990a1d027623e8523093215d476940439b7a068c61080b519f200e463780b71a5e012404e844d00862ec442280c6839301840e3c05f1986050c5d841a388b2068a071c0e31761068e05a8cf91b7a027205ac0b5184211bc22c83bc816b02dc0a680b51b7a211205ac039016e31bc0a68bb11a5e0124063844d016906865d88185845634a20bdc30109961ac438e8edc816f36f423780b681ab00e463781850316035467c41779d0a01ca020cec31a6100ae030803918de01040038097189200ac13b87b11a5905ce2bf84da822b2ec468a8ced1a5102de22b809d077a33e205ac46f077902c601c8c6f198605c402280b1089a1a4c0f986890a361c343a687531a623ab42ba8faa8163330c0228171007231bc0588d2f089e07cc28d804c8163330c7618d311d9e395a026c0071d8e277c72f404582e200e463780f300c203640208087000e2cdc71c80b70d521aac6e2851b0d161a8c3608693022e0454226844f096e34bc02683f713be0ed469a80b50cdd010e226842308ae11640b98d2f18421a34347868b0102036435586c30086339c6de80b0808700e463780f50daa01146068177008502c6058818f09d239f20b7ce39198502c66988065007231bc0038d35097e05d4027869719be09dc661818b14110276698846f000e02740b78bb11d9e124c69a80b101c630820b7c0dd02321a14361846f000e124c0acc51b0a4606840ba8d34823300e42178c6e813b34c401c8c6f19ce03d40b7809d176200ec06e817b0d821afc34186b500e6056408c884482f734c404e8bb101ba339c0b7846f000e068428d8492813b339c23780071d9e124c69a809d1e2a30820b9c03918de113422c81218d26308208cc4dd1b49)))) (q (q (ReplayFast.packedGroup 6 0x1364001803d001e1414013851d0202135443c85e717ed00f6282808f0912120c04c86030dca023401e8660811b023c2828483000605240808f1301120a7426a814b0119026600485d5153d023e0478a9f08ea0264429408f8a0a180c2758003011e2eca04cc5050cbe002454f818d055a1752047c4d510d502362f3822e810f227447f870910b9013e1a5822c804f06ac04383610a0a0d640138a1d03f619841c2837b02c6122c247802f009e3dc4751820e804f021c1ac8505011a02ec245802714d2013c4294027811a0d7c282848b0fa602ec074802714423f5404784d50dda0ce432a860d09663fc416b408f811a123c107408d804e021c1b0837b0dd9022600784890ba9009e04385051fa617a407780151032009c0078494810f14141ac80cf08de21b2021c043120d01ee15c836480ef2d645bf841c80e7190c68340518a0a121c42984a3009f0814782404d8cbe1eac306404b859e0f42022c48f0b810096310862715f5008646288d3116e00a417c401380260d6c1ae80450876014413685a70042313c012404580260d6c1ae857b0042011402686d1206a15d42bf804f0a0a01cc083804b0b4e313c26d40738c0a1e9426d404f8af601142bf857509ea12241ad8b93205e013a026c35d0af60134009835b0042087c10880250956313c4ca84f10b4e0d2c2f282a1165d0096611832308bd004e2bd802500a2004a032cc8106ad014621d829706f2166c0af85bd165d013600d8fcb10b1004e1ac902f0025010e2c389ce802715fc021802506b60d74244848d0bd617940268701035e004c7e584ab005a2cbc27883891eea0a8410c821702a2131419b401389122e4c1968b2f07123334009404d891215fc02684da809f1edc6c58dfb105d0136244848506b61f8425580b4808700941ad808f086e1f84274804b0086007c2f8819509122cbc1c48efe80971f843028357032a195c2448efe808715d45da835b0fc240d421b808f0c1a0b9c02183ef03bd010e24481728027004c6fd8a70804b010c21d8437008a40d41a68575004a18340e28546804b0d74021843b08660d3c022903506920d6c2bf8b930aea13d40df8437011a180402586e50a1a0bb4817848d08ae00940ef80138f4203ec6fd873f00262bb45ac8b0a809710ec2448457037e3bfc31b819303c20c6a022c35b0fc1010e1a4834f09e212ac258804508be122424283fb003e010a022c35d069e0d24246809b003e122424280438bca13c4303860309de410c32e900b019a145a020c613179500e624d81cc8057171403d8a690c6200aa016cb5b027a3ffa015c1451be6201c5c88f868053234c20388b2804300cc01081ee8033392c5eb40138afe2afc009800312ad004e29f857b157900262828a9f053e197a003c0130052103c1e684150032002467c8039000e14a424c84c7009500a6238801280333b0c009c00919f20504015802d008200e46378bb10076004c66180f3008634cc69883bb08c601940048cf9010e14a40148d37003234d40bf83011d921aa435881b10e521c74216840d0b0620ec2d88e2b01be035c6948c2104d2319200cc03918de03cc0048cf9008634cc0438007003236bc22e809d1842035c7158e2902fa339c69683ab169500b60208bb10026330c0218d331a62118c0048cf9099634d40c48525005a101c6d78db51dfe176c26e8647005202743a98d3701921cba016cd31001233e40218d331b6a00b426e845d0ea6308439586830e31010601c8c6f176200ec0098cc301e6010c6998d3108c6002467c8d2f108a05ec69a8db509ba1d4c395868300ed00b60048cf9000e0062009c03918de330c07980431a6634c4231800919f2001c22680131a5e113c6108089005621140bd8d3508e6149c444849700a20aea015c009029a33e2009ccc3089a34c417280131841006629389de8027002467c801301ae00e463780f3008634cc231800919f2021c00385290922277c0268d3502fe02747154013829a2ec2004c009008234bc0158175008634cc01c8c6f002600b461080d9089e1a4c056868d0d1213dc35580191c72071a016c009008200ac0ba80431a6600e4637802d1a62027c2e980450d56013a016c0a700590116004803918de01046978049005605d40218d33013e174c38b86830089004e01680130012010c69980411a5e0ee401c8c6f009200ac2328175015230840538d31013e174c04c87170d061ca421583db008b01cc77d80451761029e0218007014d02a61dc844f0d262e8c21540998012010c699802b08ca05d40438065013e1a5a016c013008634cc0208d2f077200ac01c8c6f19ce137c76c86bb0e62089c226844f07b630843c680e2802700e463780411a5e012401580431a6600b467380f509be004c08b402d808234bc0158175008634cc01c8c6f005a146c0568c21013203740708bb11a5209c433340998132330c0a180a8815b113c0f940a9801200e463780411a5e01240218d33005611940ba84f5010e2ec402f80750d062dec03984eb108a12c46d14099801200e463780411a5e010c699802b08ca05d4043800701e602647158c21099634c4053cda3006200841e682b5051900b600480431a66010469783b9007231bc024802b08ca05d40438007005a124424c844d08e234c4032809f00ea1aac38883e3009f21140a1804f02dd) (q (ReplayFast.packedGroup 6 0x235c43f80d706da2edc46440d781ae3f8446f40e381c621c40a28f9311bd051607188dd02be035e06b814482bf000c430887101be011444840e381be40bc07188e111ba237c448815f06ba215430788db0b522a540a2415f86ce000c430861501be224446e835d1f222152071d02f11be038c0a2415b8662237a06fc0df02b340bc46f4135894a011a06fc4d9008e0e7400184d711ae04d44aa896302b2037c2be897081bf2fec06f415992aa15e42b9897112e6038c1ef83c511c104d609a81458afa236209ac61511ae135c07188e101fa2f2c55540fd8d42011a074c0e90a460ec204dc0e908ea3522048c44d0d2501de03b85ad0b462c92041cb1514ee2c5a03bc4491639011e03b88ad008e020c45a40478fba011c30886491161020e5b3833a80ef15dc19d40458c2a3374022406b8c2a1e7c3bf80828097012c45e902f15ae01ac2bf8ad480d7184401a86648097152435082ec802f14d429981d7002d00d601a815b000618b4433403582b600d4316863111f2057c46988b700520be44594035812201dc2e586530caa012c7f2814d0012180448881a7006a0acc7688da50aae12d411180fd03b900d604880770b2618cc3188d85029a172c0258fe509160ae4300809b014a0fc41f48035198200bc0358339018f000c1b2406b829a0024316804b0122029403b85cb1fca19542d086310af623e40af80c702d201aa063c3d71876050c11782a309721cf4391867b0bc22be46bf88b0806b244412580c7026a00d204dc2b903d6155404d845e80ef05340258091001218042cc8f4d1b4a155c3f589e90cc1012e0a68dad091218b40a680090c6202446d686010b72165c1e586331d1636140a28c3b11f2057c176816107ea101c69e8dcf1afa156c39b8673009601dc4d741458c5a05340048c3b0c6223e43198617137e25bc579404b939e012c57940918c5a18c4319814d02be00248178c3b0122051447c81570c2e0bb447883df04aa0b3c43a83d3137d0516817800312d605144c1409182b218b404841598c5a0564001886682b30564316863310ed0566167814d001218b461d863111f2000c50381590c5a18c447c81650b4623ea0b2c14d0c620b3c004862d187623e40018a070c2e059420387990a6223ea0b2c2cf10662a220afc62d118a056e001862d140e3cb20acc83315ed055e2968531163d053631684da828b21941e9894e81ab1fb406a8259184d04f61118a7e825b197c240865c81fb04d40cb80fd02a1029e053889b04122352016c5e5005904862868bac82330c9c016411786660b8a08acfcb03bd042e2f2856d0cb5041e4a283b2819b12b47544081819a03441c185c31fc501160408044800b020400240f9810203e2080c0810cd501d6040807481f7020434e40178102005a07bc0810f6900462408659002103d66758ce908322e32079c50706f903c60e98be081d706340c78b4e81c7191c06bc4d711761a8406b40df89ae03ac46e800301be255448e857705ba2ae206fc0d711c218b45b780df09b2038c1cd892c81d7135c1b080d7142e15dc51385b51445038e470862d01ae2dbc26c8ade81bf238431680d7000625545b784d9004d035e4708b67168903563f6828104ba346a063c34f069201aa05ec0c7017a1b6c2e081251fc5031e0d58183076502f616481a8810b11cc0ad401581020052041c21b16ed020604187a90f7a0202041c63f0103031c30a80bd0fc6020c3eb80d501061f5c3fd8081010a15ec2b987f10fe609940e9852d0e4e1b5a06ac78b0fe9032627b8d83094e189c20387468107020c1ae87de8107000c3ed8083010a3cd205ec7fb017a031e00187da817b02f406383590fbd031e04080850fd21be436c82650afa1fc205ec3610fad02de6a88d5f073e341a053c89b09f6029a058c0bd1cc902b61e58f9d0b2d02a62098415006607f2053c4f711c1027e7a48353169d027602c82448133000c4ad40458cee1f243828de90de20dc462583a3055e0112044c7411fb1021e308879a80f7004c0fb40258c360092028c32f1315013e30181c2809314dc1fc4047915615f419d4045859e2e244208bbd1ba211b40ba903e807b18a42d48046804f2534022897912ca00f44bd84d7004e16d445e404786e21f3a022c03d0aee25ea015c5c50c621b84015403d9e9e18744b240278afa25da00ac1d30a5e0b4411c8e5516c21db437486e300921b643bf8e4504ca09842c4858d1d96036c227828b08ce05e434c400f8ea228e2004d02f001e011c00a8009143a173c7e980a70e02244200ac009051e14145348853047618c41d08027031a013a007c5770013136403d803d0012033400780891ecd003e0048701004e10042448050801301ec7e980450a52003c26a8505013e0024301863309d61b947ba8581013a0544111855708ae40bc47c80211165002601385050cbe00241b3801507220d748178086802b3f4c01e800901a6039c04c8505013e288403d8015175e21b43348441015209d430684b303b102a62828baf014f000c0138364813f00f4300858f0131027611280e90216155a047c9071336243a03dc5050cc22fa40138a9f0c061b947b9818d09d618045f1808f02c600c403d8599176612242c0407b804e023c001807a811f14143308a9f0c060d2c372408d926a168c49b403d8a0a11bc23a845a801f) (ReplayFast.packedGroup 6 0x218c47582d9056102061fa80470c8603d400c8bc313a214ea00dc01b00f718cc03c401b803601e61ae80328037023c2bd835d0afe314c040801b194a072c054807b00f202cc25580a301ce09d2059cc5302c205da054c2bf064d006e2bd835d0eaa00b400d8fcb1005023e2f2808f0af615fc6298081194a072c15f8118811f01a408540818afe07da03dc6330bfe2d6c0694079858218cc2ff812702420ada02ec14d0c06052c263404f863207dc62981c504e62f9413740338afe15d40348003063201e402e81f70af616e47df8c53055200cc03d804f0c0e18042a28159036e17fc2868dd3008e0b1c77485f50846277c2c283a7045e2a140e58453044e1544120404f80f601a4745804f0abe0932027c5b90b2e10fc745807b1f7e15ec03481b9010206dc74c804f029a14341638ec1015102067458249005e16e42cb807b0102195c44b8f86810301a40ac814d1f4a0c3a019c2a900ba07dc2dc8081098218047458597011e00cc688408f80d209346e98b8b1d31020602e81f71f7e01a404782c5010212340c88307040d023e15480c680bb000c2ba83190b0614c4154808f03d607bc13e82d500ba00d450381e1042613d412a849f1c6e011a02ec003055215ec5c98c53011e07bc0f582d50b0609f4034802700ba0b142ba83190a6201e412a804702660f8420380a7046612ac25780b31a2e094c0178fed08ae02a2059c3391a8d023e15481fb0af60a84629405d855202f42bd8c53020e0b4402e85f70341017605e8107000615ec5c98c53055215d418c853100d2176c059808f0392073431482d1053e0a5c02e8c250cee19140f68de103ea075437786fb033a066c1848d77025e03e436f40b385a2000c5c98c530a6208e408a826901b600d405940db98a614c40a980a7188e04540e9823905a21b5c37b877d04ca09841a38d1d19722a0406d815506e6391a0a9c1d305a212ac62886f70efa0d1c2ec8a80822b1c944114107800615ec5c982a9053902f6154800303de06bc1458bdd035102a62638149029608ba03cc2a900f1021e16882cf035101e61528047042e15d418c80031b0a021c13e8255015201e2043c57b054a07dc0238217042a000c5c98c530aea36140f8831905461f6405e801f020e070424e808703a63dbc3b182fd0319021e24e852d035e0684168862904521584043823b0b420f5c32d82bd0019041e0238575063214b403486030c2e053408a81af039a065c16883e10266101c11d80a70ac60c343b88765204a0f5c263848d028e041a08ac52d03a63dbc3b1876f0052158a05ec2170fb215ec15281f7008e08542ba831918a614b403483ad135a082c1d980bd0c0618140a680d105861d540a08147022a0a9c1eb81530a961ab43b1819704b60bec12c42a58aea361474586010a8a26b2151c57b18a615d418c800303e22e4c16e81a10c520a7a150ca4b18ba06a214fc1af05a206840478e0e853b07ac0f78195200607ca109c65b0cbe16841094297832a31c40d040678abe019a0c2c407008d01a624484d90412002405384d90af6314c03485a10b7e16e418c81f7084e338c3be8761083a011a086c5fd094e095465b819680d3002422684d90af6314c08681f700d20d841ac84c10aea0a5a086c009014e13642ba8319084e15ec0c28c5280d311342bd8c530b720a741748069021a0a5e18c8601052e165a14ec5b9089a002414e81590cba1f94260429d8b7215ec62986010c62165c18c8297884606165428046821b002408682e9087a40340c2428b8af6314a143c4f50fc108361b8820c850b15c462942838ae20c620bcd02f02f105de817817682bf40bc0af4157a05e055a035d02f00d50a0681789fa811b40bc0464043a05e010a047d02f011d00a68178028804340bc010427da05e26220b0d02f02c1073e81781ce84f340bc6224277a05e315a139d02f101109be817880c84db40bc3fb4269a05e204212ed02f15f1096e81789be84b340bc4fb4255a05e25aa122d02f145909068178a96847f40bc4d7423ba05e246a119d02f12a1089e8178a9a843b40bc50a420fa05e207a104d02f116d081681788e683fb40bc47f41fba05e21720fbd02f11f507ce817894283df40bc49f41eba05e24f20f0d02f12bd077e817892483af40bc49b41cda05e24ba0e4d02f121d071e8178938838b40bc40241c3a05e2c420dfd02f138d06d68178afa836340bc58941afa05e242a0d4d02f132d069e81789f2834740bc4c641a1a05e241a0cfd02f110906668178900832f40bc4954195a05e24120c7d02f10cd06368178876823f40bc4624083a05e263408f805080ef01dc041418b8956029a0c4c2df0c19061612085bd123d060e46888c281a7049c09080d282fb13ac053417b87b6011a0bcc85d182623ea0bbcc610bf22b5a0b7cd691ace137c67440f380121424079416b8aee27c20b4c649119d059600480a682bf21dc31588d282b70e5c2388c6a82b316e432d414581a21012048c68b0121047e2d288648183030408f40e387ba011a06fc3df008d029e053804681af377c20440a782b2029c46484d3117615f42bb88d90b6a236a053c1590afe037c448800310c2038c06f887f01ae191c0a288df02b60e4c1b68647014e143c19e8d6082b7038c0a2887f01ae0db432380df014e143c0ad8d61037a342c24c414581c6))) (q (q (ReplayFast.packedGroup 6 0x187c37483670efe086c18c8c9b0b42365c1044021804e292c0e6401b8552006c0168205009a00ac01083188057002c0b2833f000618c42e2828f03ce14f47da83670c3e08c4053859e8037000c00d8027009a0cfc00181f3032a0aac06083191af6178c38487930bda17bc1b383690ece07ac0818fff030a398a00dc01b048a01640e6401b8036013407c802b043903e600d80f900b3185402c40f9809a08ec015c02b1f8e0ff200dc04d067e000c62980c1063204d400d404d8006063c04e804d033e07ec1ac861500b2030a04ec01303f902167368c5280b30aac2f1404d86ba067a024cf01025a01b2021cd6f19d6137c6b640338aee155402c862f0066182407c40338aaa016426c862f01fe182c04e8361006631e4481403387ce084401980ff05c2279431783330c160b7c00184d900860ca402486b901160944064804d02a1010e26c83e70786084401982e113ca0ccc30582df07ae000c35c828d0ff23bfc128808502a2010c18980b71836291a07fc55500b218bc07cc4d71da90346248844d03ca03bc06882cb04ae059a079c15b0921024e0498c8a81e335740518d5e8177171418c40af863202bc0e7821101520062050c127063500ae0b285a10176002c07c83191fd2326c01584f506ce07dc21382d10c3e0bc411c86e30142065a05dc0bb01e207da05dc44d0b420cfc7a68ea301e6135405d40f38c663ffc32d88971ce102ee05d80350b0a03cc32d40f9889a008626a802081eb18c418c409f88f6027a078c5a30505031606780bf018a11da05dc0350cb902e6001800b06b2063c5c2819e815335ac0518d7081272dac0518c8c801706ac26c800309aa043c503833906c202ec0058165006a0d642508203033e040c19a80b9031a057c04984f50a0e0394376837b00fe05440958f5d0f56133c30681a50e89024e26a800b017600b4101833502be040c1ac819f05a209b4089811102ca0d840fd80f1015208241b3817b04ce280439e87370e6639142288455068a3b2c21283c10126055411a82370201002e001800b031d005606f8758801702ec0cc8359033e09b426a800306c207ec503879f0efe002c0fb817906860c6400a82848017000c26a8361140e07ec32286fb001606341ba8ab70c4a08c470085a11d46314c06f8c388177135408f40b9819e02ec28480b881e300d4245865f09060dea071c479013d036e001836103f6314c2fd818e81a7070c6c1825c819b0e645b48498819311cc78040c784ee06c427b81b4817b000c05e80e314d902f611985fb047502e64a280a88167062c0be40a98cbe135401a40818b9202040328376814f078c4f540478836011a051c419008d027e26e8446812b13741ca408f89de029a045c4f1014d021627980a6810710ec0534081887e029a03dc4e5014d01e622080a680d310dc05340678a1a029a032c50b014d017627380a680ab3f9405c40518a860d8a027c0130f710126084809e8047004c0114043883e030a01cc3eb019900ce31781168043008419d400f801e01440138033034600e4053829507da314c5c984031f920b4c18c4039804e003c01981a300722e4c5e582548073009c007825700660fb405282210846303412a403384e600cc05380b917263fec12a403394820a5418c83d707da23d4629400f80a207bc0fb800f0b42168c04183190c6200e4363865d03d60d9c16a8d1d1c8a00cc3db4039801e01440fb85a3063201440f982ab0066178a007c25704fa07dc0288fc90bba17bc0f487908013095c13e81f700a208cc24886330012029c12a8d97001e1e0427a870b0cbe3f541b38c6903e500de65a847f0506314a019c571172500b6001818e803b037c47a401b84660b7411d40138006004c2bf818e802715ec00d801d006600b4009857f18a600dc2968135047603c411f40378aea15fc18c402d8afe15ec2ba80470632314c01b802d003a00cc1c4838b094a2cbc1044037803a006c2ba80031f7e013a016c0a70036000c00e857500d200b474c8b4f007100b6016804309ea029c2bf857b0036000c00e857500d20c640fb8b9318a6055c0868047031e00dc7de880b0ec60b3c3a18df504b5010e03485b9036e18042cb8da500b900b601680a7003a00cc00d857500d2000c021857b0b7206dc15280651bba180c300814d04960c642cb8453084611e42888193008e314c2968b93009200dc18181bf0192096a024c0270192095201cc57b0071010e2bf857b014e006c001801d0aea01a401cc31903ee314c5c98157194a011c0c7803798a6010c0e982cf039a04cc0cb402d811601a45c58dc9010900762f2801b00063ffc363851e803715d47d5801b0b7201ec0ac8fbf00f200b400e860703b5007600d807905ea01ec0ac801d00723efc0168069036e15b40238b5b035a039c03385eb0b72090c2bd82570bb60c1462a859501fe183408d830b006e34842a78bef04fe025200ec03904d6006c03d81b71f7e01e40ac802d00d2019c2f585b9003a165c44b860d0616294200ec039003601e47df802d00d201ec0ac856d05ea181c2ca8fed003a012403481728073006c03c8fbf005a01a403d8159036e15b426e8b5b035a039c23987c100ce17ac17a85b90af615d40018e8b04ea3ba42818607039608442e8803900aa131c04084da80ab181c1118055026e394a040c0811106) (ReplayFast.packedGroup 6 0x53c059849f010202b4057809d009a0b3c01083d7005a015405c402d802600b4248408d811e023401c80810165029e07780a6822f03f44e24115938a2de457440f1893e011a04cc0f11799006e00d8ab4808b02cc4d98ad301320114567410d81fa2c1a07acd7100e63592079c0f311ea03d2072c4f71131019624c81e50649015e435806517e500ce02b8569025100ae07280df01e90036006802a804b0034012400980660022066c00d0199034600680d0821705ac00440eb81d60022084c00d0379041e00682508047008c00440ab801a02aa081c00d126104064f8800881ff00343c740f9801a08b207ac00d0f8503ce00688ec81cb00344c840e3801a2e3a06dcc730011035e5f1800881a72d3c00440cb9bba0022063c00d06c9030e3208008818318bc00440bd8c5a002205dc00d145502e60068a30816b003444740b3801a2232057c00d146502b60068a28814f0034165409f801a0e4204ec00d128102460068a2e811f00344cf408d801a2672043c643001102160068a3681072bd427c8ae880f300345be4077801a03f4517407380ee037c3d7403b8012037401d857d00e20fd4048868080b7086400340598012190c0398b6d01463412020c00913e20614039401b801a223455889b1008a254a006c00b001a006c06f8041006e23ba020c00d0036037c02c807900b600dc479401b801201641b0803900b6006c03c8927010a003c02d803915a60b740204079801e010430a808302d1006e01c800b06c2003c00d8040801b0d840058039001e010403c800d00372b3c491803705ba2b1a006c03900f2003c02d80410c2a0034467864915690036004805900f200e402d800f01062b4c00d800d010b15f445f4083808218545e5407980b200242be800b0072003c03c88f70106060a03cc0790011020e39e87690e46006c81288cc8103037c22540798afa003c02d80fd119a23ac3ad88f280db00a40474067935a08ba032c5530375016e004801300b60194033857d11dd019e01c80131186010406f8dcf0e7a1da4815836110b5016e01b805a80cb0164004862d00821854332405b8072233407e88b880b300242be8577008213641ac888105a223944718fd706c2215a016c083010200b202ac6290b4614c40c2879880a3188431188ce808300242bb8040809b13dc31381850eae1332020c041000600e4026803712b1013600480410c2601342be800909b2000c013862d002619944c0404d801601040018043004e00dc4b3898112fe1d6c4c2404389b20022020c00b0012184400184d9004e010407e8009000600e44a98641179619944b04041801215dc001803912ba037c4b4849f09721cf4391801b130d00e626b8008806f15f400440358a720022016cc6d092100a6014816e80571fe414940298b6e028c0214025845a01247398f00801f15dc004400b8afe002600582b900060024005857b03f607f402c818e80130024061400d8e421022005cc53055207ec2fd802c801300242b880da8013000c18c802903ee02e4004801306c200345c9800b038e065c01581cc8017002c006c57b0011002e0018c53005202e400480130632002c16e81a2801707dc5c987b70ef2314c00980250b5a192c4ec8287050100261ac80b9005207dc18c8003001600d400483610b02016c1f68ffd17b6043c091811d028e072c00681dd027a108c0348381006e003c04382f30dd21b8c3bf874b1b26034a01bc1f70a62075c0468b72806b0ce405c8029006a160400583ed17b603cc11280ae806b02e424840298016135400580350072004c1b08359028a00dc0818319030a01b4063802908260ce46b740378316020c05a8036807300d400580550b0100de04180b2806b002c26a84910af6314c18c852d06c202f2014c00b0a8600a40288009015a00e42cb8035079e0d841ac815c806b16ec2c0402980160ce426a8439001201e403680c707960c640148d6e805716b45ab400b805a002c1ac802a8017067c30a82d1006a191437582f10056002c1024035806a066408f8041020500d601583610c2a1edc722879f0ed200d40fd803700120b4430a8e7f010a020c0fb403786ce01342ed80350a3631e404e80650c2a00ac03384f50672039481183b2806b027427a802b006a185402687b71c8a1d2c3cf87690a36176c13c84e309c2108c0fd808506ce0d04096865d0b42027c62980a7006e07da053c33902da07941d9409f8b4232d473680bb03ed021616886151d9639fc11881f716563b440428318813b00d430a8501009b000c503802b03fa0d842bd8c53009a07840ef81d309b6002c1ac83af034d01ae06b8dce809b07f42bd80fd18a500ae01581fd018600b430a86770f220aa46bd81fa808f037c602402b8056047c12381028057047c2bd80df18a500866e7871f00350026004851b0026124200dc185008d002604e82a9003607dc02680030056002401381cd004201ac629400983f600240b281f7009a08e430a83fd1f623cd414d86450db21dfc38283670dd6029c6cb858b041e0874214836b04c60e940e88c488013000c0f9816503ee08cc213804d067e09f40ca80130de607ac3198a430d36030459d8009013e038c0538431019503067ad8f9106ce029a015c01b00560812053c5a10b4603d432e402b800607dc0fd818f009a08e400581650e06)) (q (ReplayFast.packedGroup 6 0x14075800b007215a4006800f175e058a007c005001600e42b4801700ba003a00bc0eb1ef9003e00b800f001a00e400583c9063a030400286091daa014c7ca823d07ea113480280110086004c2a380351d3e01940a883170196164406a85210003002c0008019179a00ec615401980361a1c00c8ba88037002c5e0803b184d006634387bf16a900066448c67000231643df8c7e802f00e40058569001a03040c48f48802b00140068143043201fc0504011800a010c0098c7880170014021801318f20014085800d000a002c1c78043002600442488035001e006c05f80ed01ce005c00a80c901ae008c0528065062e08040a8810f0032117c3348274803300e40068005070e0064001814f01ae168414c80d5000a004c7e48dfb09ee24a200cc0430006009c45e88431101005600b800d0036039c05f800f000a010c01a80130922002c1c3802d00460054002800d071a0e1c060845f04ea01ec82c4017801a006c07380bf000a010c01a80130922002c1c68387071e030410882e300323c040168713002e12f4034845e802f003400280170015006600680110036030400780050016084417180bf0086004c2488387071e008c0168095005210e40ec80188037003400580050086004c09383b1000d00660068005002f0e1c00ac003018d00460058143000a0034060807d00fe08640938e530d220c8406d83d501fd002e007800501a6010c009800d018202c43fc80c9005a013a003c47501ad0016021800f002e0034003806f006e03040058fab01621fe477f8515002202a400280151fba01b478282df06960c7a002c54100be01bc0688ee70cfe1a0c353810700b2006466a8d6f1aa205fc0024019801a0bfc0518d6919a6132c3ae4015985a028c6174011892200e41eb900508ba115c0088c09185e00343fc8eff186605fc17f8015099640c439540118922115c22e844d0ff202c4037800d01a2059c004825701aa093c00885970692365200bc00d000e00dc0058039027204fc0a08fab092202c477f844d0a2a005c1eb845d08ae2fc454785df0cfe1a04386868b0032025c00ac491089a00546198c3107761d4c21680e518c2020a00ccc8d1a0e00ec6174017801a002c05885150922113409c8eff1f56050409f8137000e01bc01b803900b2024c217867f0d021c343458693002a005c07a8d65185e160c7ee8ff71ad9005e226806f014630b47ee8d6700da3df43a9401588c2150424c80e71869001e003800b07e5001e005800714f211d424c4007802a089400a8bd517ae00dc108821f1782005c006800704f62f5c5ea846d05fe05045cc80e102ea03dc7d58018802b003400582ff002a08ac5d48bd517ae0854236800700c606cc14481f90d9a1b2c6e2801b02822e640ba807501b22d540588271014d006e00680c105fe2e0472986910636388c0c4829101c62e3200ac00d05fe00545eb8d551ae6348c0a1814919b232441ec86af1c26171c02d4015806e003406082ff002a2f541178bc108da09fc00b8141062a0c5c5cc81ff179a03840ba854d073e03ec37f8180802f002c01c8b81002e2f3c03985830036105436480c4803700345e7817f00c211b417f8bd109220edc265844d02621aa43558729154a10b45aa8fdd17a5005e0bf806108da003417f851307ea2f4426581310d562a9422e8b54802b01fc0a1800d0182002c10c8e530d220c6c0c481090931004600680c101563e1a006c00b018600440078015002e010c01c813f006e006c3fc80b1001a3fc408285690c1a37541ae809f003a026401580f2803b0094016401b8042004400e8043002e006c00f4021808601e40f2401d801e0044021801d003f1fe409d401d808600bc058820a8037000c01b84c3045d005e0a18010802b104c20a8031019e04ea008c0370086003c008801b0016005432388cf016a005c57889bb0b520dc405880cd0a2a358a00bc01d119d005602180110016006c0078051000600e40a7801f0042009c0868117059e127c0c28015022e0b3c584883d022a16a401e81130222061c00b87988043007c27d80210eb606146ec84cd01be1d244e687cd18bd0086019820d1391007e010801f012200ce06f8c96803f13ec3ad8185003e02ba010c0bb010202b200fc0df1bb1006e00580110c8e00e402180b3117a003c0288003029e006c02284fb0eb62e9c4da40118072007c001814f0086004402380130ff201ac064810701ae05442d0810f1f9226f44b480891561007e02380bd0026003c02180030ff202c4035801f01f2040c6d7802d0066054200fc043008e004c03580b1001e02f4001835d020e029c0a88033005a2b0c09485e7003e019a008c047001e0404026818500260084021800319aa018401c8055008205c43fc806b02a22f44087803301ba359463c803f006a01c46a880b70d0601dc0648011005a35c400285af0e76012c5624077808e013400780550202061402180130922000c01c806b02a200cc0878bd1089a02c406b8d6f08ea175424c802d01ce13dc6178027117a045416e816680d7004c074809b01ad015602380130086041a023c04715ea00e407e8ab4808f00e4463849f008e23ca026c00f119e00e4475804d01be2302026c06b1181008605a800f011a0084042803901e202ca010c00f004200e403b80b28043010c01c80130006) (ReplayFast.packedGroup 3 0x10e00dc00280090016000c09f803907ea113400680c1000e08bc18a83171daa014c0a0800119e2305c290825f19fd0016002800d0182000c5d5800f001600e42b490050022010c4f389e50c160c4c045804901a500260a18002800f001400880430069000e0068003000a002c003803907ea00440218013002a00d400480648007000c0058039001a0304188823d0432005c0a84003801a002c01c80c100060c6c10c801900ae054200cc00501a6004c6d74017800e001402180131d3d001e23980070009003e00580390ad2001400680eb001e04941c38162801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25726 : (runProg 6 (evenMask 217) (s25726,get4 s25726 0) p25726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h104 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s25726 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4218 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),Z5576,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1768,Z6900,Z1768,Z1768⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4972 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5699 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z7120,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352⟩,⟨⟨(R u65 Z422 65),(R (R Z5056 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,Z5825,Z1355,Z1355⟩,⟨Z2427,Z7436,Z2427,Z2427⟩,Z3613⟩,⟨⟨(R u7 Z725 7),Z5405,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1586,(R Z6754 u28 28),Z1586,Z1586⟩,(R u116 (R Z2713 u100 100) 116),Z3809⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),Z5616,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6961 u28 28),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4991 u14 14) u78 78) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1177,Z5740,Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z7162,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨(R u76 Z480 76),Z5272,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1391,Z5859,Z1391,Z1391⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z7528 u28 28),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3654⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5441,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6790,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2825,Z3841⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z5656 u100 100),Z1053,Z1053⟩,⟨Z1914,Z7041,Z1914,Z1914⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u71 Z324 71),(R (R Z5016 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,Z5773,Z1224,Z1224⟩,⟨(R u108 Z2164 108),Z7212,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3471⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5346,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1461,Z6589,Z1461,Z1461⟩,⟨(R u121 Z2548 121),Z7617,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u65 Z851 65),(R Z5480 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1678 1),(R Z6829 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2859,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4944 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5679 u100 100) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z7081,Z1977,Z1977⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5035 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5790 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7271,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z644,Z5381,Z644,Z644⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6732,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2635 u52 52),(R Z7738 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩,⟨⟨Z899,(R Z5522 u100 100),Z899,Z899⟩,⟨Z1729,Z6857,Z1729,Z1729⟩,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z4068 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4308,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z952 84),(R Z5587 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,(R Z6907 u28 28),Z1787,Z1787⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4979 u14 14) u78 78) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5703 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2070 104),(R Z7128 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3372⟩,⟨⟨(R u65 Z430 65),Z5225,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5840,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2437,(R Z7450 u28 28),Z2437,Z2437⟩,Z3617⟩,⟨⟨(R u71 Z740 71),Z5413,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1594,Z6763,Z1594,Z1594⟩,(R (R Z2741 u54 54) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4590 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5632,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1885,Z6985,Z1885,Z1885⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,Z5748,Z1196,Z1196⟩,⟨(R u57 Z2097 57),Z7185,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3424⟩,⟨⟨(R Z491 u78 78),(R Z5282 u107 107),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u76 Z1423 76),Z5864,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7578 u28 28),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3663⟩,⟨⟨(R u76 Z801 76),(R Z5453 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u94 Z1634 94),(R Z6796 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2830,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4702,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,(R Z5661 u100 100),Z1062,Z1062⟩,⟨Z1922,Z7047,Z1922,Z1922⟩,Z3231⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,Z5777,Z1228,Z1228⟩,⟨Z2204,(R Z7228 u28 28),Z2204,Z2204⟩,Z3500⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5354 u100 100) u107 107),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u94 Z1475 94),Z6715,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2560,(R Z7649 u28 28),Z2560,Z2560⟩,Z3722⟩,⟨⟨Z859,Z5494,Z859,Z859⟩,⟨(R u65 Z1695 65),Z6836,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2865,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4952 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5686 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z7087,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5041 u14 14) u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1282,(R Z5796 u107 107),Z1282,Z1282⟩,⟨Z2336,(R Z7354 u28 28),Z2336,Z2336⟩,Z3568⟩,⟨⟨(R Z650 u78 78),(R Z5387 u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1554,Z6737,Z1554,Z1554⟩,⟨(R u116 Z2646 116),(R Z7745 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3780⟩,⟨⟨(R u84 Z905 84),(R Z5530 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z6885,Z1744,Z1744⟩,(R u104 Z2914 104),(R (R Z4078 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4461,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5597 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1814 u100 100),Z6932,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z247,(R (R Z4983 u14 14) u78 78),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5707 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z7136 u28 28),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,Z3378⟩,⟨⟨Z450,(R Z5247 u100 100),Z450,Z450⟩,⟨Z1378,Z5850,Z1378,Z1378⟩,⟨(R Z2449 u107 107),Z7467,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3635⟩,⟨⟨(R u71 Z748 71),Z5421,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,Z6779,Z1600,Z1600⟩,Z2758,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4616 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5639,Z1023,Z1023⟩,⟨Z1897,(R Z6995 u28 28),Z1897,Z1897⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R Z5758 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z7193,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨(R Z518 u12 12),Z5300,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1429 84),Z5871,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),(R Z7590 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩,⟨⟨Z811,(R Z5464 u107 107),Z811,Z811⟩,⟨(R u94 Z1646 94),(R Z6808 u28 28),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2838,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R Z5669 u100 100),Z1073,Z1073⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7061,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5026 u14 14) u78 78) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z5781,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),Z7241,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3506⟩,⟨⟨(R u76 Z593 76),Z5371,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1484,Z6719,Z1484,Z1484⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7690 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3738⟩,⟨⟨Z881,Z5498,Z881,Z881⟩,⟨(R u65 Z1703 65),(R Z6841 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2872,Z3931⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4958 u14 14) u78 78),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u94 Z1116 94),(R Z5691 u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7099,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3324⟩,⟨⟨Z387,(R (R Z5045 u14 14) u78 78),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5804 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7401 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3575⟩,⟨⟨(R u7 Z710 7),Z5391,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,Z6745,Z1560,Z1560⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7753 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3786⟩,⟨⟨Z917,Z5545,Z917,Z917⟩,⟨Z1757,Z6889,Z1757,Z1757⟩,(R u57 Z2936 57),(R (R Z4099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4488 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5612,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,Z6938,Z1822,Z1822⟩,(R u57 Z3019 57)⟩,⟨⟨Z270,(R (R Z4987 u14 14) u78 78),Z270,Z270⟩,⟨(R u71 Z1171 71),Z5716,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z7151,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3385⟩,⟨⟨(R Z464 u12 12),(R Z5256 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1386,Z5855,Z1386,Z1386⟩,⟨(R Z2453 u107 107),(R Z7502 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3647⟩,⟨⟨Z758,(R Z5431 u100 100),Z758,Z758⟩,⟨Z1604,(R Z6783 u28 28),Z1604,Z1604⟩,(R (R Z2767 u118 118) u125 125),Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5646,Z1032,Z1032⟩,⟨Z1903,Z7002,Z1903,Z1903⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),Z5763,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7202,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3446⟩,⟨⟨(R u76 Z525 76),Z5312,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6457,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2541 121),Z7597,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨(R u65 Z843 65),Z5472,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6815,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2853,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4933 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5674 u100 100) u107 107),Z1077,Z1077⟩,⟨(R u104 Z1954 104),(R Z7072 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3257⟩,⟨⟨(R u7 Z336 7),(R (R Z5030 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),Z5785,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7256 u28 28),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3531⟩,⟨⟨(R Z621 u14 14),Z5376,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6725,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2613,Z7705,Z2613,Z2613⟩,Z3759⟩,⟨⟨(R u84 Z891 84),Z5511,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1714,Z6848,Z1714,Z1714⟩,Z2877,(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4965 u14 14) u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1132 7),(R Z5695 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z7107,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3333⟩,⟨⟨(R u1 Z402 1),(R (R Z5049 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u94 Z1326 94),(R Z5814 u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2404,(R Z7413 u28 28),Z2404,Z2404⟩,Z3594⟩,⟨⟨(R u7 Z719 7),Z5398,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z6750,Z1579,Z1579⟩,⟨(R u116 Z2703 116),Z7781,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3801⟩,⟨⟨(R Z938 u20 20),Z5564,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1761 u100 100),Z6893,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2945 57),(R (R Z4114 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4238,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),Z5580,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1770,Z6902,Z1770,Z1770⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4974 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5700 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2058 104),Z7121,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R Z5196 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5826,Z1358,Z1358⟩,⟨Z2429,Z7437,Z2429,Z2429⟩,Z3614⟩,⟨⟨(R u71 Z733 71),Z5406,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,Z6756,Z1588,Z1588⟩,Z2719,Z3818⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4554 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5617 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,Z6964,Z1871,Z1871⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4992 u14 14) u78 78) u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1182,Z5741,Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z7173,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3413⟩,⟨⟨(R u76 Z481 76),Z5274,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1392,Z5860,Z1392,Z1392⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z7530 u28 28),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3656⟩,⟨⟨(R Z783 u12 12),(R Z5443 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6792,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2826,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5658 u100 100),Z1056,Z1056⟩,⟨Z1919,Z7042,Z1919,Z1919⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u71 Z325 71),(R (R Z5018 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),Z5774,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,(R Z7217 u28 28),Z2171,Z2171⟩,Z3472⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5350,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6597,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z7633 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3716⟩,⟨⟨(R u65 Z853 65),Z5486,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z6830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2860,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4947 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5680 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z7082,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z5036 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5791 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7294,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R Z646 u78 78),(R Z5382 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6733,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2637 u52 52),(R Z7740 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩,⟨⟨(R u84 Z902 84),(R (R Z5523 u100 100) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,Z6860,Z1734,Z1734⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z4071 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4336 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5589 u100 100) u107 107),Z969,Z969⟩,⟨Z1788,Z6910,Z1788,Z1788⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4980 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5704 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2071 104),(R Z7129 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3373⟩,⟨⟨(R u65 Z431 65),Z5233,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,Z5841,Z1368,Z1368⟩,⟨Z2441,Z7461,Z2441,Z2441⟩,Z3619⟩,⟨⟨(R u71 Z742 71),Z5415,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,Z6764,Z1595,Z1595⟩,(R (R Z2743 u54 54) u61 61),Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4594 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5633,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1893,(R Z6992 u28 28),Z1893,Z1893⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,(R Z5753 u107 107),Z1197,Z1197⟩,⟨(R u121 Z2115 121),Z7188,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨Z493,(R Z5283 u107 107),Z493,Z493⟩,⟨(R u84 Z1425 84),Z5866,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2507,Z7581,Z2507,Z2507⟩,Z3665⟩,⟨⟨(R u76 Z803 76),Z5454,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u94 Z1635 94),Z6797,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2832,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z5665 u100 100),Z1067,Z1067⟩,⟨Z1923,Z7052,Z1923,Z1923⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,Z5778,Z1232,Z1232⟩,⟨Z2207,Z7230,Z2207,Z2207⟩,Z3501⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5355 u100 100),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u94 Z1476 94),Z6716,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7652,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3733⟩,⟨⟨Z864,Z5495,Z864,Z864⟩,⟨(R u65 Z1698 65),Z6838,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2866,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4953 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1107 94),(R Z5687 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1996 7),Z7095,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3320⟩,⟨⟨(R u71 Z368 71),(R (R Z5042 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,(R Z5797 u107 107),Z1288,Z1288⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7355 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z651,(R Z5388 u107 107),Z651,Z651⟩,⟨Z1555,(R Z6738 u28 28),Z1555,Z1555⟩,⟨(R u116 Z2647 116),(R Z7747 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3782⟩,⟨⟨(R u84 Z906 84),(R Z5531 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,Z6886,Z1746,Z1746⟩,(R u116 (R u104 Z2923 104) 116),(R (R Z4082 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4464,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z5598,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6933,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z263,(R (R Z4984 u14 14) u78 78),Z263,Z263⟩,⟨(R u71 Z1165 71),Z5712,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z7145,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3380⟩,⟨⟨Z460,(R Z5248 u100 100),Z460,Z460⟩,⟨Z1379,Z5852,Z1379,Z1379⟩,⟨(R Z2450 u107 107),Z7468,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3642⟩,⟨⟨(R u71 Z749 71),Z5425,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1601,Z6780,Z1601,Z1601⟩,Z2761,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4624,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1024,Z5640,Z1024,Z1024⟩,⟨Z1899,(R Z6998 u28 28),Z1899,Z1899⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z5759 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z7194,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨Z519,Z5301,Z519,Z519⟩,⟨(R u76 Z1430 76),Z5872,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2521 57),(R Z7591 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3675⟩,⟨⟨(R u1 Z814 1),Z5468,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),Z6809,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2848,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R Z5670 u100 100),Z1074,Z1074⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7069,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3254⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5027 u14 14) u78 78) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),Z5782,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2280 108),(R Z7249 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3517⟩,⟨⟨Z599,(R Z5373 u107 107),Z599,Z599⟩,⟨Z1485,Z6720,Z1485,Z1485⟩,⟨(R u116 Z2589 116),(R Z7694 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨Z882,Z5502,Z882,Z882⟩,⟨(R u65 Z1704 65),(R Z6842 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2873,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4960 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u94 Z1119 94),(R Z5692 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7100,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3325⟩,⟨⟨(R u1 Z389 1),(R (R Z5046 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R Z5805 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2347 u125 125),Z7403,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩,⟨⟨(R u7 Z713 7),Z5392,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1564,Z6747,Z1564,Z1564⟩,⟨(R u116 Z2697 116),(R Z7767 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3787⟩,⟨⟨Z928,Z5549,Z928,Z928⟩,⟨Z1758,Z6890,Z1758,Z1758⟩,(R u57 Z2939 57),(R (R Z4103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4508 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1007 84),Z5613,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6939,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z294 u78 78),(R (R Z4988 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5723 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z7152,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z3386⟩,⟨⟨(R u76 Z469 76),Z5266,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1388,Z5856,Z1388,Z1388⟩,⟨Z2454,(R Z7512 u28 28),Z2454,Z2454⟩,Z3649⟩,⟨⟨Z768,Z5433,Z768,Z768⟩,⟨Z1605,Z6784,Z1605,Z1605⟩,(R (R Z2769 u118 118) u125 125),Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4648,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z5648,Z1044,Z1044⟩,⟨Z1905,Z7038,Z1905,Z1905⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z5013 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),Z5766,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7204,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3449⟩,⟨⟨(R Z545 u107 107),(R Z5315 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1439 76),Z6469,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),Z7602,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R Z5475 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z6817,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2854,Z3875⟩⟩,⟨⟨⟨Z87,(R (R Z4934 u14 14) u78 78),Z87,Z87⟩,⟨Z1079,(R (R Z5675 u100 100) u107 107),Z1079,Z1079⟩,⟨Z1957,Z7075,Z1957,Z1957⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R Z5031 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5786,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z7257,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3545⟩,⟨⟨Z625,Z5377,Z625,Z625⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6728,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2626,Z7712,Z2626,Z2626⟩,Z3760⟩,⟨⟨(R u84 Z892 84),Z5515,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,Z6850,Z1723,Z1723⟩,Z2878,(R (R Z4059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4966 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1135 7),(R Z5696 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z7108 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335⟩,⟨⟨(R u65 Z415 65),(R (R Z5052 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1331 94),(R Z5816 u107 107),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2407,Z7415,Z2407,Z2407⟩,Z3596⟩,⟨⟨(R u7 Z720 7),Z5401,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1583,Z6751,Z1583,Z1583⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7795,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3803⟩,⟨⟨(R Z940 u20 20),Z5570,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1762 u100 100),Z6894,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2946 57),(R (R Z4115 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4248,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z948 84),Z5582,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1771,Z6903,Z1771,Z1771⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4977 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5701 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2059 104),Z7122,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3355⟩,⟨⟨(R u65 Z427 65),Z5206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1361,Z5837,Z1361,Z1361⟩,⟨Z2430,(R Z7445 u28 28),Z2430,Z2430⟩,Z3615⟩,⟨⟨(R u71 Z736 71),Z5407,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1589,Z6758,Z1589,Z1589⟩,Z2735,Z3820⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4562,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5623 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1873,(R Z6972 u28 28),Z1873,Z1873⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,Z5743,Z1184,Z1184⟩,⟨(R u57 Z2093 57),(R Z7178 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3415⟩,⟨⟨(R u76 Z482 76),Z5275,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1393,Z5861,Z1393,Z1393⟩,⟨(R u108 Z2487 108),Z7531,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3658⟩,⟨⟨(R u76 Z790 76),(R Z5448 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6794,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2827,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5659 u100 100),Z1058,Z1058⟩,⟨Z1920,(R Z7043 u28 28),Z1920,Z1920⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z5019 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1226 84),Z5775,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2177 108),Z7219,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3495⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5352 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6713,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z7644 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3718⟩,⟨⟨(R u65 Z854 65),Z5488,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6831,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2862,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4948 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5681 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z7084,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3317⟩,⟨⟨(R u71 Z363 71),(R (R Z5037 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5794 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z7299,Z2332,Z2332⟩,Z3564⟩,⟨⟨(R Z647 u78 78),(R Z5383 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z6734,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u116 Z2642 116),(R Z7741 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3776⟩,⟨⟨(R u84 Z903 84),(R Z5524 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1735,Z6873,Z1735,Z1735⟩,(R u116 (R u104 Z2910 104) 116),(R (R (R Z4074 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4364,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z5592 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z6916,Z1791,Z1791⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4981 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5705 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2072 104),(R Z7130 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3375⟩,⟨⟨Z436,Z5237,Z436,Z436⟩,⟨Z1372,Z5845,Z1372,Z1372⟩,⟨Z2443,Z7462,Z2443,Z2443⟩,Z3620⟩,⟨⟨(R u71 Z745 71),Z5417,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,(R Z6769 u28 28),Z1597,Z1597⟩,(R (R Z2744 u54 54) u61 61),Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4610 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5636,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1894,(R Z6993 u28 28),Z1894,Z1894⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1198,(R Z5754 u107 107),Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z7189,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨(R Z514 u12 12),Z5285,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),Z5868,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2509 57),(R Z7588 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩,⟨⟨Z804,Z5458,Z804,Z804⟩,⟨Z1637,Z6800,Z1637,Z1637⟩,Z2836,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z5666 u100 100),Z1070,Z1070⟩,⟨Z1924,Z7055,Z1924,Z1924⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5023 u14 14) u78 78) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5779,Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R Z7238 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3503⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5356 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u94 Z1478 94),Z6717,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7660,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3735⟩,⟨⟨Z869,Z5496,Z869,Z869⟩,⟨(R u65 Z1700 65),(R Z6839 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2868,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5688 u100 100),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z7096,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5043 u14 14) u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1296,(R Z5800 u107 107),Z1296,Z1296⟩,⟨(R (R Z2344 u110 110) u125 125),Z7398,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z705,(R Z5389 u107 107),Z705,Z705⟩,⟨Z1557,Z6741,Z1557,Z1557⟩,⟨Z2665,(R Z7748 u28 28),Z2665,Z2665⟩,Z3783⟩,⟨⟨Z910,Z5532,Z910,Z910⟩,⟨Z1755,Z6887,Z1755,Z1755⟩,(R u57 Z2933 57),(R (R Z4084 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4477 u100 100) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5606,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6935,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z268 u14 14),(R (R Z4985 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1167 71),Z5714,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z7146,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3382⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z5249 u100 100) u107 107),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1381,Z5853,Z1381,Z1381⟩,⟨Z2451,(R Z7491 u28 28),Z2451,Z2451⟩,Z3644⟩,⟨⟨(R u71 Z751 71),Z5426,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1602,Z6781,Z1602,Z1602⟩,Z2764,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4630,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5641,Z1025,Z1025⟩,⟨Z1900,(R Z7000 u28 28),Z1900,Z1900⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),(R Z5760 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2131 u107 107),Z7195,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3443⟩,⟨⟨(R u76 Z520 76),Z5308,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6141,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2522 57),(R Z7594 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3677⟩,⟨⟨(R u1 Z817 1),Z5470,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z6810,Z1659,Z1659⟩,Z2850,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4929 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R (R Z5672 u100 100) u107 107),Z1075,Z1075⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7070,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3255⟩,⟨⟨Z334,(R (R (R Z5028 u14 14) u78 78) u107 107),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5783,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7250 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3519⟩,⟨⟨Z615,Z5374,Z615,Z615⟩,⟨Z1487,(R Z6721 u28 28),Z1487,Z1487⟩,⟨(R u116 Z2602 116),(R Z7696 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3757⟩,⟨⟨Z884,Z5508,Z884,Z884⟩,⟨Z1706,(R Z6845 u28 28),Z1706,Z1706⟩,Z2874,Z3947⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4962 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1125 u118 118),(R Z5693 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7101,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3326⟩,⟨⟨(R u1 Z392 1),(R (R Z5047 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1319 94),(R Z5806 u107 107),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2401,Z7404,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u7 Z714 7),Z5396,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,Z6748,Z1566,Z1566⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7775,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3789⟩,⟨⟨Z932,Z5550,Z932,Z932⟩,⟨(R Z1759 u100 100),(R Z6891 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2940 57),(R (R Z4111 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),Z5614,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6940,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z295 u78 78),(R (R Z4989 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),(R Z5724 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z7155,Z2083,Z2083⟩,Z3388⟩,⟨⟨(R u76 Z470 76),Z5269,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,Z5857,Z1389,Z1389⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z7515,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3651⟩,⟨⟨Z778,Z5437,Z778,Z778⟩,⟨Z1606,Z6785,Z1606,Z1606⟩,(R (R Z2770 u118 118) u125 125),Z3839⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5652,Z1046,Z1046⟩,⟨Z1909,Z7039,Z1909,Z1909⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z5014 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z5768,Z1217,Z1217⟩,⟨(R Z2161 u46 46),(R Z7205 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469⟩,⟨⟨(R u76 Z574 76),Z5325,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6489,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2544 121),Z7605,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3712⟩,⟨⟨(R u65 Z847 65),(R Z5478 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),(R Z6819 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2855,Z3876⟩⟩,⟨⟨⟨Z88,(R (R Z4935 u14 14) u78 78),Z88,Z88⟩,⟨Z1082,(R (R Z5677 u100 100) u107 107),Z1082,Z1082⟩,⟨(R u104 Z1963 104),Z7076,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z5033 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5787,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z7258,Z2295,Z2295⟩,Z3546⟩,⟨⟨Z638,Z5379,Z638,Z638⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6730,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2632,(R Z7733 u28 28),Z2632,Z2632⟩,Z3761⟩,⟨⟨(R u84 Z894 84),Z5516,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,Z6853,Z1724,Z1724⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z4064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z4967 u14 14) u78 78) u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u7 Z1137 7),(R Z5697 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z7110,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3341⟩,⟨⟨(R u65 Z418 65),(R (R Z5053 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1338 u122 122),Z5818,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2413,Z7416,Z2413,Z2413⟩,Z3609⟩,⟨⟨(R u7 Z722 7),Z5402,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,Z6752,Z1584,Z1584⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7802,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3805⟩,⟨⟨(R Z942 u20 20),Z5574,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1764 u100 100),Z6895,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2947 57),(R (R Z4116 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4286,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),Z5586,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1773,Z6904,Z1773,Z1773⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4978 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5702 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2064 104),Z7127,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3357⟩,⟨⟨(R u65 Z428 65),Z5220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5838,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2435,(R Z7446 u28 28),Z2435,Z2435⟩,Z3616⟩,⟨⟨(R u71 Z739 71),Z5409,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1592,Z6761,Z1592,Z1592⟩,(R (R Z2740 u54 54) u61 61),Z3821⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4584,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),Z5627,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,(R Z6982 u28 28),Z1879,Z1879⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,Z5745,Z1191,Z1191⟩,⟨(R u57 Z2095 57),Z7181,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨Z486,Z5276,Z486,Z486⟩,⟨(R u84 Z1422 84),Z5862,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2489 104),(R Z7568 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3661⟩,⟨⟨(R u76 Z791 76),(R Z5452 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u94 Z1633 94),Z6795,(R u94 Z1633 94),(R u94 Z1633 94)⟩,Z2828,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,(R Z5660 u100 100),Z1060,Z1060⟩,⟨Z1921,Z7045,Z1921,Z1921⟩,Z3211⟩,⟨⟨(R u71 Z327 71),(R (R Z5020 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1227 84),Z5776,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7224,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3498⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5353 u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6714,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2556,(R Z7645 u28 28),Z2556,Z2556⟩,Z3719⟩,⟨⟨(R u65 Z856 65),Z5492,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z6833,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2864,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4950 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5685 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z7085 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5040 u14 14) u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1280 121),(R Z5795 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z7322 u28 28),Z2334,Z2334⟩,Z3566⟩,⟨⟨(R Z649 u78 78),(R Z5384 u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1553,Z6735,Z1553,Z1553⟩,⟨(R u116 Z2645 116),(R Z7742 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3778⟩,⟨⟨(R u84 Z904 84),(R Z5525 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z6884,Z1743,Z1743⟩,(R u116 Z2911 116),(R (R (R Z4076 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4416,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R Z5596 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6925,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4982 u14 14) u78 78) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5706 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2076 104),(R Z7131 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3376⟩,⟨⟨Z440,Z5245,Z440,Z440⟩,⟨Z1374,Z5848,Z1374,Z1374⟩,⟨(R Z2448 u107 107),Z7465,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3633⟩,⟨⟨(R u71 Z746 71),(R Z5419 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1598,Z6773,Z1598,Z1598⟩,Z2757,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4614 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z5638,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1895,(R Z6994 u28 28),Z1895,Z1895⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1202,(R Z5755 u107 107),Z1202,Z1202⟩,⟨(R u121 Z2119 121),Z7191,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨(R Z515 u12 12),Z5296,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5869,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u57 Z2512 57),(R Z7589 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩,⟨⟨(R Z808 u78 78),Z5462,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1638,Z6807,Z1638,Z1638⟩,Z2837,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z5667 u100 100),Z1072,Z1072⟩,⟨Z1931,Z7057,Z1931,Z1931⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5024 u14 14) u78 78) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5780,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),Z7240,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5361 u100 100),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u94 Z1481 94),Z6718,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2585 u54 54),(R Z7689 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3737⟩,⟨⟨Z873,Z5497,Z873,Z873⟩,⟨(R u65 Z1701 65),(R Z6840 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2869,Z3886⟩⟩,⟨⟨⟨Z141,(R (R Z4956 u14 14) u78 78),Z141,Z141⟩,⟨(R u94 Z1110 94),(R Z5689 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7097 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3323⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5044 u14 14) u78 78),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5802 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7400,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3574⟩,⟨⟨(R u7 Z707 7),Z5390,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z6742,Z1558,Z1558⟩,⟨(R u116 Z2694 116),(R Z7751 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3784⟩,⟨⟨Z915,Z5540,Z915,Z915⟩,⟨Z1756,Z6888,Z1756,Z1756⟩,(R u57 Z2935 57),(R (R (R Z4088 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4479 u100 100) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5609,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1817 u107 107),(R Z6936 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3018⟩,⟨⟨(R Z269 u14 14),(R (R Z4986 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1169 71),Z5715,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2080 104),Z7149,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3384⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5250 u100 100),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1384,Z5854,Z1384,Z1384⟩,⟨(R Z2452 u107 107),Z7494,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3645⟩,⟨⟨Z754,Z5429,Z754,Z754⟩,⟨Z1603,Z6782,Z1603,Z1603⟩,(R (R Z2766 u118 118) u125 125),Z3830⟩⟩,⟨⟨⟨Z35,Z4642,Z35,Z35⟩,⟨Z1028,Z5642,Z1028,Z1028⟩,⟨Z1902,Z7001,Z1902,Z1902⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z318 71),(R (R Z5010 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z5761,Z1212,Z1212⟩,⟨Z2136,Z7199,Z2136,Z2136⟩,Z3445⟩,⟨⟨(R u76 Z522 76),Z5310,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1435 84),(R Z6409 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2538 121),(R Z7596 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩,⟨⟨(R u1 Z823 1),Z5471,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z6812,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2852,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4930 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5673 u100 100) u107 107),Z1076,Z1076⟩,⟨(R u104 Z1951 104),Z7071,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3256⟩,⟨⟨(R u7 Z335 7),(R (R Z5029 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),Z5784,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7251 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3530⟩,⟨⟨(R Z620 u14 14),Z5375,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1499 u125 125),Z6723,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7697,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3758⟩,⟨⟨(R Z887 u20 20),(R Z5509 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,(R Z6847 u28 28),Z1712,Z1712⟩,Z2876,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4964 u14 14) u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1129,(R Z5694 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z7106,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3331⟩,⟨⟨(R u1 Z398 1),(R (R Z5048 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1320 94),(R Z5812 u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2402,Z7412,Z2402,Z2402⟩,Z3593⟩,⟨⟨(R u7 Z716 7),Z5397,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,Z6749,Z1578,Z1578⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7779,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3791⟩,⟨⟨Z935,(R Z5557 u107 107),Z935,Z935⟩,⟨(R Z1760 u100 100),Z6892,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2941 57),(R (R Z4113 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5615,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6949 u28 28),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u57 Z3022 57)⟩,⟨⟨Z296,(R (R Z4990 u14 14) u78 78),Z296,Z296⟩,⟨(R u71 Z1175 71),Z5738,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z7157,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨Z476,Z5271,Z476,Z476⟩,⟨Z1390,Z5858,Z1390,Z1390⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7522 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3653⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5438,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1614,Z6787,Z1614,Z1614⟩,(R Z2771 u125 125),Z3840⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4650,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R (R Z5654 u100 100) u107 107),Z1049,Z1049⟩,⟨Z1911,Z7040,Z1911,Z1911⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z5015 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),Z5772,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7207,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3470⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5338,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1447,(R Z6537 u28 28),Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z7612,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R Z5479 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),Z6823,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2856,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4940 u14 14) u78 78) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5678 u100 100) u107 107),Z1088,Z1088⟩,⟨(R (R Z1975 u110 110) u118 118),Z7079,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z5034 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R Z5789 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z7262,Z2310,Z2310⟩,Z3547⟩,⟨⟨Z641,Z5380,Z641,Z641⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6731,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R Z2634 u52 52),(R Z7734 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩,⟨⟨Z897,Z5519,Z897,Z897⟩,⟨Z1726,Z6855,Z1726,Z1726⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4971 u14 14) u78 78),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1139 7),(R Z5698 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z7118 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨(R u65 Z421 65),(R (R Z5054 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5821,Z1341,Z1341⟩,⟨Z2426,(R Z7434 u28 28),Z2426,Z2426⟩,Z3611⟩,⟨⟨(R u7 Z723 7),Z5403,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,Z6753,Z1585,Z1585⟩,(R u116 (R u84 Z2710 84) 116),Z3806⟩,⟨⟨Z943,Z5575,Z943,Z943⟩,⟨Z1767,Z6898,Z1767,Z1767⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4120 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25726 ok25726)
