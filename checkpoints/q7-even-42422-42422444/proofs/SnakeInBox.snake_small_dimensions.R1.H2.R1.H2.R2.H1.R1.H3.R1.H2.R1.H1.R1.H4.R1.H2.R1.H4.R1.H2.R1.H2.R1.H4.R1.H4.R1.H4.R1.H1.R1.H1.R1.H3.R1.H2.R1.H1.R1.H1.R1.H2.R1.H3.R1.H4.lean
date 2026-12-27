import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864793392365174842) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 8043645207327418089526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 792716003695263766) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046280383705464964) (lf 981883680853491740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 918836585679126586) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 1130507970141470742) (lf 48933972254741) (lf 48933972254741)) (lf 17249018081)) (node (node (lf 116560313360516) (lf 123152416636956) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953559227) (lf 12885770304) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 1130531061228175402) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 6510092317) (lf 819754096684089396) (lf 6510092317) (lf 6510092317)) (node (lf 8412670172896167502018) (lf 9150548947436481200212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012188368994) (lf 855758701897170952) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3252619))) (node (node (node (lf 1597579) (lf 12885426187) (lf 1597579) (lf 1597579)) (node (lf 3020251173) (lf 112162400469046) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 1130531058946473992) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 8560226106682844512324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 954865381221548060) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 1026922976736215098) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856315822162) (lf 1130511268944838682) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3547567)) (node (node (lf 5972877321) (lf 819749697295401004) (lf 5972877321) (lf 5972877321)) (node (lf 106115691405487) (lf 8043744296414825070664) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708973774) (lf 1103496270666399806) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244351)) (node (node (lf 8338730055520019054755) (lf 8265042163909842763828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200178888) (lf 9150593984532266614870) (lf 126458200178888) (lf 126458200178888)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633)) (lf 3539327))) (node (node (node (lf 11074084997) (lf 119856096428122) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580074636) (lf 1008906380545622070) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750363153) (lf 1130514566540247052) (lf 53331750363153) (lf 53331750363153)) (lf 16712130775)) (node (node (lf 9731940489) (lf 1116998268757737500) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 109964048269376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 1103496268921569316) (lf 8120901719) (lf 8120901719)) (lf 3227927)) (node (node (lf 837756402512576650) (lf 918828889097732140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17248559295) (lf 9150611991234194735176) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668560) (lf 1130525565817438282) (lf 140752589668560) (lf 140752589668560)) (lf 3391829)) (node (node (lf 125906229502117) (lf 116560312827956) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 136354072559706) (lf 15638012101) (lf 15638012101)) (node (lf 7181459499) (lf 7010528436916257636364) (lf 7181459499) (lf 7181459499)) (lf 229387))) (node (node (node (lf 221195) (lf 136348770959466) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 8043645209526441345082) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1103489670777962516) (lf 1728595) (lf 1728595)) (lf 2056379)) (node (node (lf 12013723795) (lf 1008922871206674460) (lf 12013723795) (lf 12013723795)) (node (lf 136352328237236) (lf 963875880487796800) (lf 136352328237236) (lf 136352328237236)) (node (lf 1558297154224209946) (lf 134701315194918) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211559)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 9150593979034708475980) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 1130534363252768862) (lf 7047258149) (lf 7047258149)) (lf 3457381)) (node (node (lf 1368201) (lf 12080463924) (lf 1368201) (lf 1368201)) (node (lf 58829979607107) (lf 15435907174) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 7010528441314304147476) (lf 69826438291535) (lf 69826438291535)) (lf 954862086377865268)))) (node (node (node (node (lf 286727) (lf 981886982677020730) (lf 286727) (lf 286727)) (node (lf 102816082665643) (lf 105565330604086) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1130500272620437512) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 6272631660065350516762) (lf 2007251) (lf 2007251))) (node (node (lf 139271) (lf 1116991671687872540) (lf 139271) (lf 139271)) (node (lf 1466419) (lf 8412670162993851039802) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1130517865746268182) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3187075)) (node (node (lf 118209782145171) (lf 125351439925276) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 12885934144) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1130511270421233712) (lf 69825364451415) (lf 69825364451415)) (lf 3506485)) (node (node (lf 10625756967207314882576) (lf 102266661453876) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 8412670172895966150788) (lf 1008922871877861460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 8560172030501967134728) (lf 16577798375) (lf 16577798375)) (lf 3449251))) (node (node (node (lf 873787397950750852) (lf 13422911560) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292645) (lf 8412679167994082541622) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1130484879725854732) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 8781650089261079969866) (lf 2007221) (lf 2007221))) (node (node (lf 927837191354318986) (lf 102261695397916) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (node (lf 16577716439) (lf 1130525562596212762) (lf 16577716439) (lf 16577716439)) (lf 3293449)) (node (node (lf 729097) (lf 837764095804915756) (lf 729097) (lf 729097)) (node (lf 7084410014100092207262) (lf 963880279876485192) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1004422578034032798) (lf 1130525565012131902) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408193)) (node (node (lf 55528894275589) (lf 900818889976905780) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874309) (lf 14362329174) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608659657) (lf 666609716570521612) (lf 128108608659657) (lf 128108608659657)) (lf 102263909990428))) (node (node (node (lf 13221601413) (lf 119856096591962) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1035927976967716918) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 1130525561656688652) (lf 114912858317001) (lf 114912858317001)) (lf 16577650871)) (node (node (lf 14026940553) (lf 109958276907036) (lf 14026940553) (lf 14026940553)) (node (lf 12819292327) (lf 8486421113790339317824) (lf 12819292327) (lf 12819292327)) (node (lf 66526426865737) (lf 1103509463061299236) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 8043618172539877081226) (lf 7896161321232462676012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 109959619362888) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 134704133767248) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 56628540137507) (lf 8412679166894570913844) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012041) (lf 9150612004428334268512) (lf 15638012041) (lf 15638012041)) (node (lf 13355938164155175485482) (lf 6272568606372032331796) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 810742500255236140))) (node (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 134700107235348) (lf 5839151171) (lf 5839151171)) (lf 2105589)) (node (node (lf 1220629) (lf 1117009263874179100) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 8412697187890150195264) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 1103509463195516966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326247)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 1026932873683042380) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 630578720528236552) (lf 128108474425541) (lf 128108474425541)) (lf 3309929)) (node (node (lf 1351817) (lf 7084387493895012302902) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385788735498) (lf 1032298) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538449985582) (lf 855765298966937620) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 12080734260)))) (node (node (node (node (lf 548899) (lf 12482723851) (lf 548899) (lf 548899)) (node (lf 837765199746654346) (lf 8412616117599299239990) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793800333) (lf 1103492968507588616) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 855774095059959844) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 954863182198259740) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 963872583295090746) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 1103509462121775126) (lf 121510330671253) (lf 121510330671253)) (lf 3252619)) (node (node (lf 117659959222418) (lf 126452293746716) (lf 117659959222418) (lf 117659959222418)) (node (lf 69823350956087) (lf 112163608428616) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424395685918) (lf 134701986283568) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424567)) (node (node (lf 6644080675) (lf 8265006135112823734324) (lf 6644080675) (lf 6644080675)) (node (lf 14430101705) (lf 9150611997831264501844) (lf 14430101705) (lf 14430101705)) (node (lf 16577847527) (lf 999873890375893000) (lf 16577847527) (lf 16577847527)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1117004867103031372) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 963870384271835190) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 1130493675819008012) (lf 1695947) (lf 1695947)) (lf 8121147479)) (node (node (lf 3288473613) (lf 900825483422728220) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 102263037968442) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 1130494776941264932) (lf 48934106603593) (lf 48934106603593)) (lf 3244301)) (node (node (lf 50031738724379) (lf 9150449846254446313516) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 981894678385999944) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338129) (lf 1130514570298343492) (lf 6510338129) (lf 6510338129)) (lf 3227973)) (node (node (lf 15369281699) (lf 918833287144243252) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 9150593986731289870426) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 5682272791614206427148) (lf 136904835899593) (lf 136904835899593)) (lf 116557561364508))) (node (node (node (lf 73735) (lf 15301640203) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1116992771199942710) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 1130488178797658132) (lf 114912724066449) (lf 114912724066449)) (lf 206716307161192)) (node (node (lf 1812111379) (lf 963882476215304220) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 8043735284817523802176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1130496976098770982) (lf 6510288969) (lf 6510288969)) (lf 3490077)) (node (node (lf 1279038238836817932) (lf 954857687458938924) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 116561923440716) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1103512764549021776) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 88859811120685952352403462) (lf 8412724202890844700724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249731208) (lf 136354475212896) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 827469) (lf 8559964871516177481748) (lf 827469) (lf 827469)) (lf 981879286095626284))) (node (node (node (lf 42334217805837) (lf 837764092583575580) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605713) (lf 109963645616186) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 1103512760522489876) (lf 14295916739) (lf 14295916739)) (lf 2007229)) (node (node (lf 5704687637) (lf 14362001436) (lf 5704687637) (lf 5704687637)) (node (lf 105016045559979) (lf 1008911876761583680) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956382669815962) (lf 1130500274902138922) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260715)) (node (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 13691076684) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099005867797004484) (lf 666607517547266056) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3285391)) (node (node (lf 1908913) (lf 8043618185729653817398) (lf 1908913) (lf 1908913)) (node (lf 927853687049044106) (lf 1103463281693196296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 936830092259754004) (lf 131407076245678) (lf 131407076245678)) (lf 864791193341919286)))) (node (node (node (node (lf 1335429) (lf 954868683447631936) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 8265060179407863906358) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989720716) (lf 134699301928968) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056371) (lf 8191291221909447508030) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 12214255644) (lf 1433745) (lf 1433745)) (node (lf 12550840499) (lf 981886981804605498) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 1130494776270176282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3350935)) (node (node (lf 1543675913) (lf 136347898544156) (lf 1543675913) (lf 1543675913)) (node (lf 69823216672799) (lf 954873079279550536) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025162959) (lf 1130531061630828592) (lf 123710025162959) (lf 123710025162959)) (lf 3391803)) (node (node (lf 15235063971) (lf 864790092957876276) (lf 15235063971) (lf 15235063971)) (node (lf 15503909071) (lf 136353669906516) (lf 15503909071) (lf 15503909071)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1117009265149542484) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580123812) (lf 981884782781349942) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1958095) (lf 1130496974353940492) (lf 1958095) (lf 1958095)) (lf 8523800631)) (node (node (lf 5435957257) (lf 981890277923356700) (lf 5435957257) (lf 5435957257)) (node (lf 12148056213) (lf 7822320312737077985344) (lf 12148056213) (lf 12148056213)) (node (lf 66526963769431) (lf 1130500274499485732) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 109962706092076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 9150593976835685220424) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942032) (lf 1130534361507938372) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342667)) (node (node (lf 15369347237) (lf 8043735278220454035508) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 126458467762266) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425608) (lf 6493947545257412608012) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 119856096296988))) (node (node (node (lf 9740205138888510980100) (lf 15436177510) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 7379562422871689527354) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 1130496974890811412) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130793)) (node (node (lf 10403094675) (lf 13690830876) (lf 10403094675) (lf 10403094675)) (node (lf 2039991) (lf 9150539929242110165056) (lf 2039991) (lf 2039991)) (node (lf 52232909905947) (lf 1103489671985922086) (lf 52232909905947) (lf 52232909905947)) (lf 3195173)) (node (node (lf 516127) (lf 981879283881033772) (lf 516127) (lf 516127)) (node (lf 15235375299) (lf 981896877409255500) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 134705744511064) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 1035927981531652258) (lf 1026919678201331764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50032947060803) (lf 15301689444) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 7010456383720266088468) (lf 69826438324327) (lf 69826438324327)) (lf 1116987274916986924))) (node (node (node (lf 112711552868493) (lf 837768490630152220) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 8043699252721969889338) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 1103473178237517846) (lf 14430134419) (lf 14430134419)) (lf 1720444884563640414)) (node (node (lf 98966046916740) (lf 1117012562409111580) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150620029082) (lf 1026926275271098432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 134701583630378) (lf 15101305045) (lf 15101305045)) (lf 3244337)) (node (node (lf 532509) (lf 7822239241346715402292) (lf 532509) (lf 532509)) (node (lf 125908377247941) (lf 13691240524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867796758692) (lf 675614716802023432) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359091)) (node (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1130488177992351752) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 693636811892932630) (lf 974931) (lf 974931)) (lf 12214255627))))) (node (node (node (node (node (lf 90117) (lf 918836587893719098) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 8265006136212335362102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 1103475376321282056) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 855766398478565398) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401546) (lf 1008905279020367900) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 112162668904506) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 1103489670912180246) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 17249018049)) (node (node (lf 1237015) (lf 15033171996) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1116998268758081600) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 1130534359763107882) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 532497) (lf 7084387492795500675124) (lf 532497) (lf 532497)) (node (lf 7822338331541218279556) (lf 8265123246295321624660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238713586335782) (lf 7674728314962298044424) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375481))) (node (node (node (lf 1335443) (lf 1116998270033264704) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8043735279319965663286) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103512759717183496) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 999906875724726340) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 981886979388424220) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1130514567479771162) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 172041) (lf 100067101294636) (lf 172041) (lf 172041)) (node (lf 106115691405471) (lf 8265105225299742343240) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708973726) (lf 1130517868430622782) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277119)) (node (node (lf 1351717) (lf 8412616116499787612212) (lf 1351717) (lf 1351717)) (node (lf 126458200178882) (lf 125358687682646) (lf 126458200178882) (lf 126458200178882)) (node (lf 1621353597059760200) (lf 7231790286609372577804) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 94567328481308))) (node (node (node (lf 13221568645) (lf 14630469643) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1026920777712959542) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 1103496267310956556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712130743)) (node (node (lf 11879456909) (lf 105561572507676) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 7822338327135587500096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 1130517866685792292) (lf 53332287332425) (lf 53332287332425)) (lf 3277079)) (node (node (lf 981871590588432522) (lf 112161729380396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744817) (lf 126457259802696) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652176) (lf 1103509465611436106) (lf 140752589652176) (lf 140752589652176)) (lf 3490133)) (node (node (lf 125905692565637) (lf 9150539922645040398388) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 14630764634) (lf 13490495625) (lf 13490495625)) (node (lf 7181262891) (lf 7453250294686092181516) (lf 7181262891) (lf 7181262891)) (lf 1138716))) (node (node (node (lf 352267) (lf 9329164394) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 8265006138411358617658) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1130514567077117972) (lf 5839167571) (lf 5839167571)) (lf 2105595)) (node (node (lf 14161207443) (lf 1026937269984591900) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 117660629778496) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 137999850078246) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227943)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1008918475173527628) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1103512766159634536) (lf 57731139018789) (lf 57731139018789)) (lf 3359079)) (node (node (lf 1908903) (lf 98964503085108) (lf 1908903) (lf 1908903)) (node (lf 99739700883462732043010058) (lf 136354877866086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 765693306419363860) (lf 69826438291503) (lf 69826438291503)) (lf 1008905281906409524)))) (node (node (node (node (lf 286731) (lf 1008908580441292858) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 9150449851752004452406) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1103486371437723656) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 6493992588950267789338) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 98964502642716) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 116560715481146) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 134700241453078) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195139)) (node (node (lf 118209782210711) (lf 15301640220) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 1116998269160849472) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1130514568956166192) (lf 69825364451407) (lf 69825364451407)) (lf 3522869)) (node (node (lf 1335331) (lf 837768495193604148) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 123159530176596) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257831) (lf 936823495189987336) (lf 15638257831) (lf 15638257831)) (lf 3473785))) (node (node (node (lf 1089541) (lf 981896878281670732) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 8486466144289054965814) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 1130485979237498892) (lf 1712335) (lf 1712335)) (node (lf 2023543) (lf 999913472794493008) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 12482723868) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1035930177333149754) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038103) (lf 1130531060154433562) (lf 14967038103) (lf 14967038103)) (lf 3326217)) (node (node (lf 1269787) (lf 7822284272944942678060) (lf 1269787) (lf 1269787)) (node (lf 864796144299327662) (lf 8265123239698251857992) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 1103509464806129726) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 10773132750418740527108) (lf 7896125296833490157620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 8412724223781565628506) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257893) (lf 8191020978444014092300) (lf 15638257893) (lf 15638257893)) (lf 105557411463175))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1103509461450686476) (lf 123709085573325) (lf 123709085573325)) (lf 1117028512710705334)) (node (node (lf 14027202705) (lf 13422362652) (lf 14027202705) (lf 14027202705)) (node (lf 12819292311) (lf 918839884214009920) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 1130531060825522212) (lf 5973385289) (lf 5973385289)) (lf 3244315)) (node (node (lf 1946378261) (lf 8486457131592242069548) (lf 1946378261) (lf 1946378261)) (node (lf 1614019) (lf 136352864600136) (lf 1614019) (lf 1614019)) (node (lf 7181492323) (lf 1103503968455868496) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 10846928735012479320070) (lf 117659824472116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 1026943868799320160) (lf 114912455598217) (lf 114912455598217)) (node (lf 876645) (lf 7453160227091591118868) (lf 876645) (lf 876645)) (lf 819749699509993516))) (node (node (node (lf 1400971) (lf 1032203) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 9150449853951027707962) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 1130525562193559572) (lf 6107586627) (lf 6107586627)) (lf 2105565)) (node (node (lf 29139004465171) (lf 116556688949276) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629402) (lf 119859653066816) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 1103512761730449446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162411)) (node (node (lf 14966579355) (lf 11543593004) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 1035940071595622476) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425509) (lf 5534689829625983565832) (lf 128108474425509) (lf 128108474425509)) (lf 3342697)) (node (node (lf 1908901) (lf 7379535399074901999670) (lf 1908901) (lf 1908901)) (node (lf 120410416455883) (lf 16644030584) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538181550126) (lf 8191210134026410508308) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1116991672963498036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483387450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837764100167843978) (lf 900819988146356278) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 990906280989769924) (lf 1130514566271811592) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023603) (lf 7010555475006696325162) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 981884780365135900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 8265123232001670463546) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 1130531059885998102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3285391)) (node (node (lf 117659959279767) (lf 868380) (lf 117659959279767) (lf 117659959279767)) (node (lf 69823216705591) (lf 9150503904843137646664) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 138000521166896) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3473719)) (node (node (lf 2886000675) (lf 864790091615698996) (lf 2886000675) (lf 2886000675)) (node (lf 15503843529) (lf 1026937271729553492) (lf 15503843529) (lf 15503843529)) (node (lf 16040911015) (lf 1044909887320686600) (lf 16040911015) (lf 16040911015)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 112159515197516) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 8486484158687564480566) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103473177566429196) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 5435957261) (lf 918839882200645660) (lf 5435957261) (lf 5435957261)) (node (lf 169328347742228) (lf 136351925076026) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882133) (lf 1103475378200330276) (lf 66526426882133) (lf 66526426882133)) (lf 3293453)) (node (node (lf 50031738740763) (lf 7527172396562072010796) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 8412724213885960978504) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510288977) (lf 1103496271069052996) (lf 6510288977) (lf 6510288977)) (lf 3457353)) (node (node (lf 125905692565667) (lf 112162266251316) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 1008926171754922074) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016101) (lf 675616915825278988) (lf 16712016101) (lf 16712016101)) (lf 117657073008668))) (node (node (node (lf 188423) (lf 15301959780) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 100064014712886) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1103472078591655956) (lf 123709085556881) (lf 123709085556881)) (lf 206716307161176)) (node (node (lf 1812127763) (lf 1008918473160097820) (lf 1812127763) (lf 1812127763)) (node (lf 1499317) (lf 8412670166292385923136) (lf 1499317) (lf 1499317)) (node (lf 8120967257) (lf 1130500274633703462) (lf 8120967257) (lf 8120967257)) (lf 3178785)) (node (node (lf 1302559) (lf 8265105209906579554348) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 954875279644983372) (lf 1663171) (lf 1663171)) (node (lf 15504007363) (lf 1130534362313244752) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 12282355879) (lf 8486511179185817124916) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 15033417824) (lf 1663051) (lf 1663051)) (node (lf 827437) (lf 6051225691885624573972) (lf 827437) (lf 827437)) (lf 1008900883859898412))) (node (node (node (lf 80999653353768227677749252) (lf 864785690750451740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 900822188511789114) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (lf 1810621)) (node (node (lf 46732801187861) (lf 1008926169741606940) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 123158187999296) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1130507971483648042) (lf 15101305051) (lf 15101305051)) (lf 3309867)) (node (node (lf 4362330141) (lf 11543756844) (lf 4362330141) (lf 4362330141)) (node (lf 125908377215173) (lf 1117004865827848268) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099005867797004452) (lf 8559955857719852957704) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3309935)) (node (node (lf 15637815433) (lf 8264979114614571089974) (lf 15637815433) (lf 15637815433)) (node (lf 981897982156300426) (lf 1130484879457419272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040706222) (lf 999880487445659668) (lf 16040706222) (lf 16040706222)) (lf 918834388870463542)))) (node (node (node (node (lf 1597573) (lf 963875882702389312) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8412634131997808754742) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 137997836812296) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 999903577189843006) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 100064014286876) (lf 1695889) (lf 1695889)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653250196) (lf 1130496975293464602) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3449251)) (node (node (lf 5972877333) (lf 7527082324569524437036) (lf 5972877333) (lf 5972877333)) (node (lf 96111964126363120197550110) (lf 116561655005256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162911) (lf 1130534360165761072) (lf 123710025162911) (lf 123710025162911)) (lf 3440955)) (node (node (lf 11476983971) (lf 7527172400960118521908) (lf 11476983971) (lf 11476983971)) (node (lf 117661570236610) (lf 14228111444) (lf 117661570236610) (lf 117661570236610)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045)) (lf 3408255))) (node (node (node (lf 78582687194285503361908741) (lf 1008923973604081750) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 792728653582860428) (lf 8412724203990356328502) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1103478675124649996) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 401425) (lf 1026926274868150300) (lf 401425) (lf 401425)) (node (lf 9002857884217955877012) (lf 8043681241621995257920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1130507971080994852) (lf 6510288983) (lf 6510288983)) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 9150485875051465343020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575613) (lf 1008916276150272072) (lf 12953575613) (lf 12953575613)) (node (lf 123709958095056) (lf 1130517869235929162) (lf 123709958095056) (lf 123709958095056)) (lf 3178833)) (node (node (lf 15369412773) (lf 8265096207105371308084) (lf 15369412773) (lf 15369412773)) (node (lf 12101532535098593321028) (lf 14630600794) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7449960547) (lf 7010456379322219577356) (lf 7449960547) (lf 7449960547)) (lf 123151744991239))) (node (node (node (lf 13490069641) (lf 868359) (lf 13490069641) (lf 13490069641)) (node (lf 11879702695) (lf 7527136375461634375738) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1103478675661520916) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018089)) (node (node (lf 12013707411) (lf 1117004865827602460) (lf 12013707411) (lf 12013707411)) (node (lf 1581237) (lf 954868682575216704) (lf 1581237) (lf 1581237)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 778271) (lf 119858310889516) (lf 778271) (lf 778271)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 57731139264581) (lf 134706147213400) (lf 57731139264581) (lf 57731139264581)) (lf 3490145)) (node (node (lf 1368229) (lf 125356405981236) (lf 1368229) (lf 1368229)) (node (lf 58829979623499) (lf 125352782151780) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 693635712381304852) (lf 61030076833871) (lf 61030076833871)) (lf 94567329153068))) (node (node (node (lf 112711552835717) (lf 864790088797028380) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381430800) (lf 8265060181606887161914) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (lf 1720444884563640382)) (node (node (lf 116558232961156) (lf 119855223881756) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 125357211287616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 138000118513706) (lf 15101305037) (lf 15101305037)) (lf 3260721)) (node (node (lf 794653) (lf 8043600170231632674868) (lf 794653) (lf 794653)) (node (lf 117111747289221) (lf 8265105231896812109908) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8559964864919107715080) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 32438747504683) (lf 9150422830154240180278) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448843) (lf 1103472077786349576) (lf 5436448843) (lf 5436448843)) (node (lf 974899) (lf 738672808166719510) (lf 974899) (lf 974899)) (lf 1116992772475125814))))) (node (node (node (node (node (lf 286725) (lf 954865384912748602) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 8412580088802280210486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 1130496974085505032) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 999881586957287446) (lf 2056437) (lf 2056437))) (node (node (lf 918828891447050372) (lf 1026919677798285340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766673) (lf 918836587021303866) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 1130514567211335702) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17248821441)) (node (node (lf 5838921751) (lf 1117015860944044060) (lf 5838921751) (lf 5838921751)) (node (lf 12685107373) (lf 105561572851776) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 1130507971886301232) (lf 69825498701911) (lf 69825498701911)) (lf 3424565)) (node (node (lf 794689) (lf 7527109350565335220276) (lf 794689) (lf 794689)) (node (lf 8412634141899923931268) (lf 119860995244116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257891) (lf 882780299661443080) (lf 15638257891) (lf 15638257891)) (lf 3408249))) (node (node (node (lf 1597587) (lf 105561572507659) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 954863183674900534) (lf 3288703013) (lf 3288703013)) (node (lf 7449731147) (lf 1130534357481406472) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1044942872669519940) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 1008908577555300380) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 1130517866014703642) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178761)) (node (node (lf 729109) (lf 7084387488397454164012) (lf 729109) (lf 729109)) (node (lf 105015911309487) (lf 117661166649416) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 134702925807678) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3350935)) (node (node (lf 55528894275619) (lf 109963242962996) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 14362165334) (lf 1646665) (lf 1646665)) (node (lf 1621361843598311496) (lf 7453151215494289850380) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 98965375057948))) (node (node (node (lf 10000375941) (lf 14630871130) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1130517865075179532) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16577781975)) (node (node (lf 14026940557) (lf 963880277192015900) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 8265060184905422045248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 134701180977188) (lf 66526963769429) (lf 66526963769429)) (lf 3293463)) (node (node (lf 981886983952621706) (lf 9150503889449974857772) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1153027620231151792) (lf 13422641224) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1859683) (lf 1130531063375659082) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 8412526040113556504708) (lf 954862085505450036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 1026943867457142880) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801067) (lf 7010555458514021908492) (lf 61030076801067) (lf 61030076801067)) (lf 136348770959388))) (node (node (node (lf 614411) (lf 16643981319) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 8412580091001303466042) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (lf 2056413)) (node (node (lf 14161240211) (lf 116555346771996) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115755) (lf 963875881829974080) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765570287405265141786) (lf 1103503965637296166) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260711)) (node (node (lf 6375858207) (lf 1026915280154820652) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904130) (lf 1026932872340865100) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549)) (lf 3457383)) (node (node (lf 1450149) (lf 136351522422836) (lf 1450149) (lf 1450149)) (node (lf 99740291179273090748661770) (lf 15436071014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538450182190) (lf 792714904183635988) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 12080021511)))) (node (node (node (node (lf 286739) (lf 102261695397895) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 864791192469504054) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1130507969201946632) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 7010528450110397169700) (lf 2056439) (lf 2056439))) (node (node (lf 647175) (lf 837769590141796380) (lf 647175) (lf 647175)) (node (lf 3959857203) (lf 8412679170193105797178) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785989) (lf 137998776336406) (lf 121510330785989) (lf 121510330785989)) (lf 3219847)) (node (node (lf 100066162565266) (lf 125352782102556) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356244535) (lf 8265060189303468556360) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1103496269726875696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359031)) (node (node (lf 2617548835) (lf 7527136372163099492404) (lf 2617548835) (lf 2617548835)) (node (lf 14430052547) (lf 9150593983432754987092) (lf 14430052547) (lf 14430052547)) (node (lf 16040911075) (lf 8191291192222633558024) (lf 16040911075) (lf 16040911075)) (lf 3506553))) (node (node (node (lf 872488965) (lf 13690830859) (lf 872488965) (lf 872488965)) (node (lf 103915460059301) (lf 963870382929657910) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 1130488178260787212) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 1044949469739286608) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 1116994970222805020) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 12483117114) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951382) (lf 1130534358689366042) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178765)) (node (node (lf 50029859676187) (lf 864785693569187884) (lf 50029859676187) (lf 50029859676187)) (node (lf 864796144299327646) (lf 119860189937736) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690018385) (lf 1130531062570352702) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 10773348923200854310916) (lf 8265060178308352278580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 1008926170412744794) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 8559955859918876213260) (lf 136904835915977) (lf 136904835915977)) (lf 105562444922908))) (node (node (node (lf 13221666949) (lf 1117015862219309152) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1035927978309894198) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1130534357749841932) (lf 123709085573321) (lf 123709085573321)) (lf 2039929)) (node (node (lf 936845489248239752) (lf 109959619084316) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282290327) (lf 112163071557696) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 1103512761596231716) (lf 8120901717) (lf 8120901717)) (lf 3277083)) (node (node (lf 1946378253) (lf 116559775957036) (lf 1946378253) (lf 1946378253)) (node (lf 13624713411) (lf 13422805064) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130525566220091472) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 10847144907794593103878) (lf 981883681927544884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 126458870415456) (lf 128106595131529) (lf 128106595131529)) (node (lf 876621) (lf 7674521155976508391444) (lf 876621) (lf 876621)) (lf 954857688331354156))) (node (node (node (lf 1663115) (lf 1138814) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 864793391492759610) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 1103509461987557396) (lf 14430150867) (lf 14430150867)) (lf 2105533)) (node (node (lf 3557007381) (lf 1026938369496236060) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814563866) (lf 9150566950839874437184) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 1130534359494672422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195179)) (node (node (lf 12819095703) (lf 1116987273641803820) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 126457528238156) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 5682263782215928414216) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 15637717129) (lf 7822257256844736544822) (lf 15637717129) (lf 15637717129)) (node (lf 120410282221763) (lf 1103458883646619656) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 882786896731209748) (lf 16040902862) (lf 16040902862)) (lf 837769590141796359)))) (node (node (node (node (lf 1138821) (lf 1116994971498381370) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 109963377180726) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990906280989769868) (lf 1103496267042521096) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056419) (lf 1071953475720118320) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 1026920777309929500) (lf 1187979) (lf 1187979)) (node (lf 3959840803) (lf 981886980462428218) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653364884) (lf 1130534358420930582) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293443)) (node (node (lf 963870386419851410) (lf 16643981340) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 69823216705567) (lf 8265096218100487585864) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195735) (lf 1130525564072607792) (lf 123710025195735) (lf 123710025195735)) (lf 3522871)) (node (node (lf 11476967587) (lf 105565196386356) (lf 11476967587) (lf 11476967587)) (node (lf 15503909065) (lf 126458065109076) (lf 15503909065) (lf 15503909065)) (node (lf 16577781927) (lf 5534689831825006821388) (lf 16577781927) (lf 16577781927)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 1008922874092453972) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 981884781439172662) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1130494775330652172) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 139273) (lf 954868679756480540) (lf 139273) (lf 139273)) (node (lf 12148170901) (lf 12483280954) (lf 12148170901) (lf 12148170901)) (node (lf 5973401685) (lf 1130496975964553252) (lf 5973401685) (lf 5973401685)) (lf 3162383)) (node (node (lf 85231410240267290920763402) (lf 7822320301741961707564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1008916274808094792) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 134703328460868) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211)) (node (node (lf 12148121765) (lf 9150503893848021368884) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 125358956118106) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241481) (lf 6051225687487578062860) (lf 15638241481) (lf 15638241481)) (lf 119852807454727))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 1103473178103300116) (lf 123709085524113) (lf 123709085524113)) (lf 206716307046488)) (node (node (lf 5570224147) (lf 1026932871938015260) (lf 5570224147) (lf 5570224147)) (node (lf 16711606453) (lf 954868681233039424) (lf 16711606453) (lf 16711606453)) (node (lf 8120901705) (lf 1103486373450989606) (lf 8120901705) (lf 8120901705)) (lf 3277089)) (node (node (lf 253979) (lf 8412679162496524402732) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 117661435084876) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 134705073340504) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 15503646887) (lf 123157382692916) (lf 15503646887) (lf 15503646887)) (node (lf 50033081294923) (lf 1117015861346893920) (lf 50033081294923) (lf 50033081294923)) (node (lf 630829) (lf 6272586620770541846548) (lf 630829) (lf 630829)) (lf 94567328989228))) (node (node (node (lf 81000833945388945089052676) (lf 11543085084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369129474381430828) (lf 7822338323837052616762) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698602707) (lf 1130488178931875862) (lf 14698602707) (lf 14698602707)) (lf 1153058959936684220)) (node (node (lf 117110136283283) (lf 119853881704476) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 9150593972437638709312) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 6509813789) (lf 6863008549512073887796) (lf 6509813789) (lf 6509813789)) (node (lf 117111478853765) (lf 112158642618444) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003056068993060733092) (lf 6493929528659879837704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342703)) (node (node (lf 1908873) (lf 8412553067204515938358) (lf 1908873) (lf 1908873)) (node (lf 981897982089117834) (lf 1103464381204840456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 1044916484390453268) (lf 131407076245678) (lf 131407076245678)) (lf 981884783653765174)))) (node (node (node (node (lf 1204363) (lf 981890277923356679) (lf 1204363) (lf 1204363)) (node (lf 3288703019) (lf 8486421108292781178934) (lf 3288703019) (lf 3288703019)) (node (lf 5436465227) (lf 1130525561388253192) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 936856480538820676) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 864793387331960860) (lf 1302667) (lf 1302667)) (node (lf 12148170899) (lf 9150593969139103825978) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1130500273828397082) (lf 1761367) (lf 1761367)) (lf 3457285)) (node (node (lf 188425) (lf 810742498040643628) (lf 188425) (lf 188425)) (node (lf 96114251527134608856825886) (lf 9150539933640156676168) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245099727) (lf 1130511271360757822) (lf 122610245099727) (lf 122610245099727)) (lf 3506491)) (node (node (lf 12013854883) (lf 7822320306140008218676) (lf 12013854883) (lf 12013854883)) (node (lf 126457663258818) (lf 8412724221582542372950) (lf 126457663258818) (lf 126457663258818)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 14362001419) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580123788) (lf 1008906379203444790) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 1130500272888872972) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 663569) (lf 105560230330396) (lf 663569) (lf 663569)) (node (lf 1499191) (lf 8265042170506912530496) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 1103489671851704356) (lf 66526426882121) (lf 66526426882121)) (lf 3293455)) (node (node (lf 120409073901723) (lf 8265060173910305767468) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421873) (lf 8486529204579442917448) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668572) (lf 134703731114058) (lf 140752589668572) (lf 140752589668572)) (lf 3342673)) (node (node (lf 15369281669) (lf 8412670159695316156468) (lf 15369281669) (lf 15369281669)) (node (lf 12101532535098593320968) (lf 1117012562409242714) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7449960523) (lf 693631314334793740) (lf 7449960523) (lf 7449960523)) (lf 123154631229468))) (node (node (node (lf 109960827576452) (lf 868363) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 7822284280641524072506) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 1130500273425743892) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1153058410315284712)) (node (node (lf 14161191059) (lf 112158642372636) (lf 14161191059) (lf 14161191059)) (node (lf 2039989) (lf 8265105220901695832128) (lf 2039989) (lf 2039989)) (node (lf 1558297154224275530) (lf 1103496269055787046) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309861)) (node (node (lf 2080595991) (lf 8412724198492798189612) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1008918473831350348) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264549) (lf 138004682096728) (lf 57731139264549) (lf 57731139264549)) (lf 3514795)) (node (node (lf 11208532105) (lf 1026919679543509044) (lf 11208532105) (lf 11208532105)) (node (lf 58829174300739) (lf 136354743648356) (lf 58829174300739) (lf 58829174300739)) (node (lf 69826438324303) (lf 738671708655091732) (lf 69826438324303) (lf 69826438324303)) (lf 837768496066019380))) (node (node (node (lf 774698310208405636) (lf 918833285130780700) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 8412634134196832010298) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (lf 1720444884563509310)) (node (node (lf 116560313360530) (lf 1026943867054456860) (lf 116560313360530) (lf 116560313360530)) (node (lf 9224218816401005428890) (lf 1026926276613275712) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 1130525563669954602) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 4362313745) (lf 819754095341912116) (lf 4362313745) (lf 4362313745)) (node (lf 125907840311429) (lf 8412679184486756958292) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 693629115311538184) (lf 61029942616103) (lf 61029942616103)) (lf 3424627)) (node (node (lf 58827831877675) (lf 837769594705231926) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1130493675550572552) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 747680007421476886) (lf 811059) (lf 811059)) (lf 100064887291958))))) (node (node (node (node (node (lf 548869) (lf 963872584167505978) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 864791191127326774) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1103478674856214536) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 1044917583902081046) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 12080021532) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 8265096210403906191418) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544182333624451366932) (lf 1103496267982045206) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 141303889002688)) (node (node (lf 84023517546408279781031942) (lf 123153758814236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 136352327729216) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 1103489672657010736) (lf 69825498701903) (lf 69825498701903)) (lf 3473717)) (node (node (lf 6510092305) (lf 8412553066105004310580) (lf 6510092305) (lf 6510092305)) (node (lf 8412670170696942895236) (lf 8412724220483030745172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 8191237149027105013768) (lf 16040927463) (lf 16040927463)) (lf 3424633))) (node (node (node (lf 1597603) (lf 105562445430848) (lf 1597603) (lf 1597603)) (node (lf 3288702989) (lf 116560447045686) (lf 3288702989) (lf 3288702989)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 999910174259609674) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 1026922976333217820) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1026922978078392378) (lf 12550824083) (lf 12550824083)) (node (lf 14967038163) (lf 137999044771866) (lf 14967038163) (lf 14967038163)) (lf 3227913)) (node (node (lf 5972860937) (lf 8043618180232095678508) (lf 5972860937) (lf 5972860937)) (node (lf 105015911309471) (lf 9150548940839411433544) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926440472734) (lf 138001460691006) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375425)) (node (node (lf 55528894341157) (lf 9150485879449511854132) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 136353804124246) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835916005) (lf 7674512144379207122956) (lf 136904835916005) (lf 136904835916005)) (lf 100064886702108))) (node (node (node (lf 11074117765) (lf 1117012563684425818) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1026920779055136822) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 134699570364428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16577781943)) (node (node (lf 11879456905) (lf 1008916274136809500) (lf 11879456905) (lf 11879456905)) (node (lf 12282388631) (lf 8412634137495366893632) (lf 12282388631) (lf 12282388631)) (node (lf 6510288981) (lf 1130525563267301412) (lf 6510288981) (lf 6510288981)) (lf 3162395)) (node (node (lf 981886983751221386) (lf 918828890439909420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 1117002666804592712) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130534361910591562) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 1368103) (lf 8265105214304626065460) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 125359358771296) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 5682272796012252938260) (lf 61030076604459) (lf 61030076604459)) (lf 9329164316))) (node (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 864793390150582330) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1130517865612050452) (lf 6107619411) (lf 6107619411)) (lf 2056381)) (node (node (lf 7748434236364146507923) (lf 14227767324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 8265123235300205346880) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1130525563401519142) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 125358016593996) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134550210374361710628) (lf 5460866824533992112136) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3228009)) (node (node (lf 11879620745) (lf 12080627764) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385855918090) (lf 16643981418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 7453340371076686266388) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 12080021515)))) (node (node (node (node (lf 548883) (lf 102263910383674) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 7527172402059630149686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1103489669972656136) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 7010555471708161441828) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 864791188308672540) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 963872581952913466) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 1130525562327777302) (lf 117112149942421) (lf 117112149942421)) (lf 3227907)) (node (node (lf 117658348609682) (lf 15435874332) (lf 117658348609682) (lf 117658348609682)) (node (lf 69823350956091) (lf 918844282260521032) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 1130517867491098672) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408183)) (node (node (lf 2885984291) (lf 7822284277342989189172) (lf 2885984291) (lf 2885984291)) (node (lf 15503794371) (lf 125358553464916) (lf 15503794371) (lf 15503794371)) (node (lf 15504007335) (lf 8560226073697495678984) (lf 15504007335) (lf 15504007335)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 13691347020) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 117659958689846) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1103472078054785036) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 1044957166320730200) (lf 8121147495) (lf 8121147495))) (node (node (lf 139277) (lf 102263037575196) (lf 139277) (lf 139277)) (node (lf 169328347856916) (lf 1116994970223198266) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348821) (lf 1103473179177041956) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)) (node (node (lf 50029725442067) (lf 105564659515436) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144299262110) (lf 9150566955237920948296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338137) (lf 1130534361105285182) (lf 6510338137) (lf 6510338137)) (lf 3547567)) (node (node (lf 11611185315) (lf 8412634130898297126964) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 123159932829786) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 8781316788803793485836) (lf 16712016103) (lf 16712016103)) (lf 116553869918215))) (node (node (node (lf 13221798021) (lf 15301640199) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 12214681654) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1130485979774369812) (lf 123709085556937) (lf 123709085556937)) (lf 1693419988264484952)) (node (node (lf 1204243) (lf 954875276826345500) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 9150503900445091135552) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 1130534359360454692) (lf 66526963769417) (lf 66526963769417)) (lf 3391773)) (node (node (lf 1946329101) (lf 9150539918246993887276) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 8265096220299510841420) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1103509466014089296) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 10847144912193109417990) (lf 119858847760436) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035209) (lf 15033253984) (lf 128107132035209) (lf 128107132035209)) (node (lf 876589) (lf 675621313871790100) (lf 876589) (lf 876589)) (lf 963864887586111532))) (node (node (node (lf 1155085) (lf 136348771008632) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8265042167208377647162) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1130531059751780372) (lf 14698586323) (lf 14698586323)) (lf 2007261)) (node (node (lf 5704491029) (lf 117654858416156) (lf 5704491029) (lf 5704491029)) (node (lf 1414162721943142426) (lf 981890280339488832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 1103478677137915946) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244331)) (node (node (lf 14966579351) (lf 94566456573996) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 1035940072937799756) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474179749) (lf 7010429355525432049672) (lf 128108474179749) (lf 128108474179749)) (lf 3244399)) (node (node (lf 1450121) (lf 7896044233139708969014) (lf 1450121) (lf 1450121)) (node (lf 8043708269824413548682) (lf 1130480481410842632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902830) (lf 909808494495481876) (lf 16040902830) (lf 16040902830)) (lf 837769595577647158)))) (node (node (node (node (lf 1204357) (lf 102263910547514) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 900819989488533558) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 1130517864806744072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 936853182003937342) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 100062672109596) (lf 1302673) (lf 1302673)) (node (lf 12282405043) (lf 119859250413626) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1130493676758532122) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3318163)) (node (node (lf 188437) (lf 1032220) (lf 188437) (lf 188437)) (node (lf 69823216672815) (lf 8412670170690432434248) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195727) (lf 1103509463866605616) (lf 123710025195727) (lf 123710025195727)) (lf 3359035)) (node (node (lf 12013838499) (lf 9150449850652492824628) (lf 12013838499) (lf 12013838499)) (node (lf 15503909059) (lf 14227947604) (lf 15503909059) (lf 15503909059)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 14227767307) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 119858981978166) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 1103475376589717516) (lf 1827023) (lf 1827023)) (lf 8523800663)) (node (node (lf 3288473609) (lf 963875879145439260) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 7527172407557188288576) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 1103478676735262756) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 900814490588217388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592305) (lf 123158724870216) (lf 4362592305) (lf 4362592305)) (node (lf 141302345490641) (lf 1103509465208782916) (lf 141302345490641) (lf 141302345490641)) (lf 3293515)) (node (node (lf 11611185285) (lf 918833288486420532) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 1035947768177016922) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 6272586616372495335436) (lf 16712016073) (lf 16712016073)) (lf 119852807454731))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 12214845494) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1130494775867523092) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249018103)) (node (node (lf 10134659219) (lf 112157300195356) (lf 10134659219) (lf 10134659219)) (node (lf 1581239) (lf 116561118134336) (lf 1581239) (lf 1581239)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 253975) (lf 117659287601196) (lf 253975) (lf 253975)) (node (lf 1859779) (lf 119860458373196) (lf 1859779) (lf 1859779)) (node (lf 1035953273856082082) (lf 138003608223832) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3318163)) (node (node (lf 127005875298467) (lf 9150593965840568942644) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 126459138850916) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 6493947549655459119124) (lf 1957999) (lf 1957999)) (lf 11543863340))) (node (node (node (lf 81000834017446539126980612) (lf 819754091852234780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 7896125300132025040954) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 1130493676490096662) (lf 14430134467) (lf 14430134467)) (lf 69826438225983)) (node (node (lf 117110136283269) (lf 14630469660) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150620029098) (lf 1008911878103760960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 1130517867088445482) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 6510092319) (lf 7084369478396991160372) (lf 6510092319) (lf 6510092319)) (node (lf 125907571875973) (lf 136353133035596) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 7010438362724686807048) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3482023)) (node (node (lf 1044931881714614408) (lf 837769593363054646) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 1071938082557329428) (lf 131407076245678) (lf 131407076245678)) (lf 100064887128118)))) (node (node (node (node (lf 1335435) (lf 105560230330379) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 918834386655871030) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103509461182251016) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 8191291225207982391364) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 918836583665713180) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 1008908579568877626) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470487) (lf 1130507970409906202) (lf 52232641470487) (lf 52232641470487)) (lf 3514795)) (node (node (lf 729111) (lf 98967589650476) (lf 729111) (lf 729111)) (node (lf 106115691405495) (lf 954873080621727816) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099679) (lf 1130514569895690302) (lf 122610245099679) (lf 122610245099679)) (lf 3522875)) (node (node (lf 15235080355) (lf 7896107282434980642868) (lf 15235080355) (lf 15235080355)) (node (lf 126458200129730) (lf 123159664394326) (lf 126458200129730) (lf 126458200129730)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 1117010364661170262) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 123157516910646) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 1130507969470382092) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791)) (node (node (lf 5436219409) (lf 12885426204) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 900825485704495168) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 1130514568150859812) (lf 5973401673) (lf 5973401673)) (lf 3326223)) (node (node (lf 120409073868947) (lf 8412634126500250615852) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575601) (lf 125357748158536) (lf 12953575601) (lf 12953575601)) (node (lf 1153045214564942032) (lf 138002265997386) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375445)) (node (node (lf 99517413499013) (lf 8486457135990288580660) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 119855224012890) (lf 14027399365) (lf 14027399365)) (node (lf 7449960491) (lf 7010501415318493364236) (lf 7449960491) (lf 7449960491)) (lf 9329000476))) (node (node (node (lf 106507) (lf 1138794) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 7896071256936496496698) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 1130507970007253012) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2056411)) (node (node (lf 10403111059) (lf 981901273039798300) (lf 10403111059) (lf 10403111059)) (node (lf 2040001) (lf 8412679173491640680512) (lf 2040001) (lf 2040001)) (node (lf 1558297154224275482) (lf 1130517866820010022) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162407)) (node (node (lf 4228112411) (lf 1008900881645305900) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 123158993305676) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806309) (lf 1103509466953613406) (lf 6778806309) (lf 6778806309)) (lf 3391845)) (node (node (lf 1450151) (lf 126455917625396) (lf 1450151) (lf 1450151)) (node (lf 58829979639883) (lf 15301853284) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 747678907909849108) (lf 69826438324271) (lf 69826438324271)) (lf 864790093830291508))) (node (node (node (lf 918813498284261508) (lf 954862082686615580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751783085) (lf 8486421110491804434490) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1130500273559961622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1720444884026638398)) (node (node (lf 954862087049461892) (lf 1035951066443415580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 126456722931776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1103509463463952426) (lf 1826911) (lf 1826911)) (lf 3326257)) (node (node (lf 6509797393) (lf 100067638165556) (lf 6509797393) (lf 6509797393)) (node (lf 125908377182341) (lf 117661971955796) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 792708307113869320) (lf 61029808365607) (lf 61029808365607)) (lf 3506547)) (node (node (lf 58827831894059) (lf 7896071254737473241142) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996997) (lf 1103473177297993736) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 765694405930991638) (lf 679987) (lf 679987)) (lf 864793387331960839))))))
set_option maxRecDepth 524288 in
private def p27063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4e33386610d261b1c0338eeb1daa099c78d82391e3b066c10a4f1b9df23b52788c18f00c610342048d391a8e00e41a480129df3198419f8f109dab3b5477c4f17857a0cd47864e799cf209ca77cceeb199e33b40c680550d8e019c77c86930cc23c5c68d825d0456340c031824d1e3a3c6c19982bd03961b8c3c086b90152106c0494f1b8d261b1c1158d03049a018c02a866102e2358476280930d721a443718ed3057a3c6a78ecf171a3602d40f78c249e370cfc1954f179dd6333c676818d0d8e019c34982170cce1984137823904c608540118eef195a018478b8f1981763c4a78bc2630d8e019c77c841b1d8a02a40b88d609e27091c02a866101263b3435c83350d220cac37182bd03953bae3638693042e198411782331a06346c03182451dd6054c0b8816d1ac2325476280530176024c35c86910dc63c4c6768ecd1e2b3b4c19a82bd06553c4e77581530d8e1a4c1178d0300c608cc68d824502e23584762816d192a014c05d80930d6a1a2437a821704e6198419a8f1185920caa787c2671de70b241994ee19dc21b7a775ceeb03d23092775cef31dd53c361398e7903953c2e3c886de9e131984782c33305ae0cba363c6c7013a3c22363c6931dfe199c363823f1e1205b464a811d1e093c263498eff1e0f09743308f029e0b079c6124f03867e0cba780c7930d911b1e62686931dfe02bc76a825d00be085c330865f045208546678023004e00d47778cad029a01cc35686890d8e3c0419780a502e205b41fa8d61192a351c06984db026d3c06349833f1dff199c330823d048201ac1318efa9df31a4c3338661012a025c04c832f050a3be411e8efd84823bee0ca82149df31a4c330809701320cbc1428d1b066a3b0404d8095042e197c03c80c501820fcc6a98c251a8e3b54164805100ca33b412386fa9def024c3648ef58f261ada765c0931d961b4a764cec9029a019c62646938cc21a4c68d833f06560b2c64a81ef023a3092349cebb1a061a4c10c8ccf04363134023806703d2309403e8ec11de70b2c778c11d19293bbe0b48e989ddb011c03e4eeb824604746398c951dd3035c0864ee783961b0c3b886e49dc31e443524edd878e01724adc3f707c51a4e349865f12b51a4e75d86931a053b6e21580a89d7719840358eda8d273b7419a8ebb1dc23b540318ee70132027c053824304ce09746768d1b00aa1a4a773c6611dcb0b2c1994edd9dba3aee7708ed50cc2197c64a8ee91ac23b9c19780a704c614a4681849d1dca033c0698eba9dcf32540298ee11daa0cd47738099013e029c121825d04c6346c68180630d253b9e77086611dcd3ba67708ec309b63b646564ee785ae0cca772c0530cc20cac19782bd0486099c0838ced0d8a064c0e58ee38d2e1b9a761c65f1d853b8632f817102d2358465684db1d853b7e37380930d2e1af276ec66105960caa767c6610cbe3b3a76dc26304213b66330865f1daf01a40a24ed582a6198432f815502ae32b464a80691d9d3b4e0c981ca9da3198432f81449d9f037c0a44ecd84e6024c37a8ecb8f221ad237dc65f017e09cc37a86890d6a024c20e8ec28d27198432f80bb04e61bd437d86890d261ad436a80931d8a3584292852b03123b240a28cac9d93052c0a68c73189a3b1e022807c9d8b197c2118ec39d02351a760c661012e02641994ebf8c5a19ec75ece410c9d3aee6568e998cc2197c3b1c06902911a8e3c186a30ec61602722c62d1c890cb630b860d073a0e7c21b84ac86570cb4051832a8e2b189c1b784fd09251a863508714833f3a6438b419d833a067c3104eb98c4616b432e4eb7890a3ad63a186530d3f1a7c3c64eb39d3a3a9e75387969d6318bc2cf864e9d5f1d0c146869f0e120aba756c62d0cf93aae1578ea98f0a1c0e3ca87029d4f1a8c3c186529d4b17fc1574ea38c5a194a750c19900513a7e35187269d3b18e433e470d8f321c3274dc7971d331e643804e9785160aba74ac10505851df63be86008e971e643a5469b8d361c4416147478f321d1a382c7890e093a4e01180250aad3a4631e84bb1d1f0414251420d84c60832746c261041d1d6627e83790825117e29a87870f121d6222bc4570136117a2b8c6250ae13a2e31c831105813a26258846309053a1e0cb81951ce908b60ca822d0419039e25584a701cd3a1615b80db01f13a0e1a98e589d0301b4218835307e939fe5b38e7d96ee166c5b64e7b84ee39e636f8e778f221bd217ec661060a0bf273ac66105f939ce18386749ce30e74322839a9cdf10c4736c39d0b1316142c486209cd702840144199832e06643104e698c8a10c41ce4e6788620e6a732c65d0c7e19041d14ab392e20c145594e63887602a223fc0dd08fd3986307861b0959397e27d8418926324c41828a6a9cbb19845584e5b8f221cea72cc06d08620fba72bcc1309b6307272ac629037615e2729c42b077e148e1a5839c8a43148c05285209ca310ac1e3839c9c9f03241e5805c9c9b10ac1e3839a9c9718cc26986529c93066c106475f8f2a1d7a723c6170c12115627d8674889b113422a80a89c8b1944721c67b1c831e0c71fc7990f2d38f631884c10ca5039607281429c7738ec5c584b3173d38ee25c84c516fd38e631986529c6f11c423980289c6b38d42e781bb13c138d60dc81bb123d38ce149830d05d138c60cd826103b1) (q (ReplayFast.packedGroup 6 0x171c0c98eab03ea07ac5fb8c77016e08641018f1d8dda3cc413b4eab8c2a18342cb8c93196315f45f04c31843230c24acceab0ca11dbe349808d010e011c3b78cd118f6014c2128065049602ec0ab8ed5043232c40f4811d18011dbe63d8053084a0194125866100d6098c1088215042e008c7778c9902ba09d605d8ed4808f3cdc046865f008e09d4357ce8119b51a663c986ae84eb1a4c046876f008e2564043865f0afa3a047a98d45043207ac65f421d857a3b4a0f6c65f1e69011e4ac816d1d9e3c9c3b7857b010e023434986650cc6197c21285c7043a326402a857d19563cf46548275042e086410d8c97185a07b40238bf9016e1a645dd8be90a0614e45e7469980ce0f14062842b1ca60e740408ca1068e0fdc0198ca707ca0ebc39c80590d321aaa13ac19300aa09d210ec69312b2171c0b6808d043a3c7479e8ce69e3b197c7a6421d8d2625640b68ecf1e4e021c10e8f1c9eb33cf46244f1d832601542e382758496198410186eb0dda1a2434686f50dc23b4c15e832b066a09d24acc16d1d9e3c9c3b78693010e092c04686610cbe334464d80551d023cf405d8cf519fa10940b084db01261ad435b86b90d121a3434886f50e6a1b8c4ac81cb1d830af478e49598cbe3a0467a842500220fa42ec8bc28edf05b47678693010e092c046865f1d023cf43b78f3719a233f464d8cf5084e019405d805502da3cf467e866102c225640498ecd0d720cd4348832b0dc60af40e7495982da3cf467e84db02c2019402a821712b2024c05580b7016230147a48c3892b3085c03280550cc21adc35c868d0d221b2439a86e3039e073415e800d00223b04199813707c6027c1fb8071010630e23b7c16d1e7a3b3c3498087049602343b78f530b8e3d6464c895919cd3d66031805503263c7c7aac2030dc22ede3c986ec92b31a4c046808702da1dbc7a985c703f2199c32f86150c1a136c5db89590b2e07ac11c4f5380c605b479e865f1d023b3c6518cdb1a8205840c984271e313c8679086e29ea332c40238f508edf3cf4767824b1ea610942e385e70ede1a443718f5519ce3d5e02a8f1e9eab197c42d8bbb1e3e136c64c4f538436086410b80631e7a197c7408ecf049631046518cdb197e350402a8f1f008e109c0b086e30d221ae404980bf1a76019c7a8c0c500f92aa63308aa917c101d60aa814d012601d47a7c6b50f221ab27a5c0b1044609da7a4c067007a01f27a1c0930d321afa79dc6b901253cde0b6866104c63b92792c18b04293c7e0c981cc810f02343498f1f010e05b47a58f251e6d021e78f80871e6f02d46044087811a1a4c0438f4b1e4b334c67881931e82095402a86670cc2185430681f503d2165c68c82390afa073437186910ede25a42f38aa983fa2aa2043cc7f1e3e02ac0438f250d26023466982550c2a18340518169193a034c05e80b51a1e302479b81e90b2e34642be803d00ce01543338661197206340e686e10d1a1a2c7288027068e08540098239007202042068d089e3f3c9403386931e820234669825500aa198478f80a302a605b40b48c9d00c2024c35c86910dc63cdc68c857d039a062c0c9821519e13c7e7928067011a334c3498f491e9633c478480a71e763c7c7a14f3b8cbe3b3c64e8e811a16171c79d8d151e9b136c5dd4f4b8cc2098c7824f498cc201840318c9d19e23a641318f47804608527a1cf4104aa015433080930d721a443718f43057a0ccc1318cf1032607342be8d191e6f07d479b4f4380aa19840e58ed3031633c413182149e4b1a4c7a0808d19a6095402a86611dfe30f475d805f19e23c947a28f471e86024c19980a71e3e197c7678c9d02c23ce468a4f478326017c12a80550cbe1adc35c868d0d221bb437181cd0afa34647408d0b0b8e080c10f81eb19713d160578c3c9e4b02346698eff1d7633c40c98c3d0d263d0412a8055057a072c37186910d723c947a1c05f02a63d0a792ccd31dfe3aec678819304aa015415e81cb0dc61a4435c8c3d00be3d047928f43815e024a7a0c65f084a3cfe7408d0a9e4b3c94767815519393b3e0348ece9e7b10dc79dc65f1e7312ac2944f2582a63c7e76c8f24811b1984133808d02a63c12779c9691e7225aa046c6931e3e3bcc0464f398bb225ca76ac0930d6a1a2437a8276811b3bfc75d82670cc2076c16481e106560ccc19a817102da023479b8ed5185604745f74f3798123cae08e8c7e9dab018c10d80b11e55023632f808d084a3a0476a4f1f9de63bfc75d82670d2619841648f1f06653cd67408ca28dfb1bf42108c169e671abc798c7930ded3cbe036842901513bce0ed8ef28d831e043604f2d8d823c863c086b88dfb092c7908ecc8d2f1a5c37e4f2b8496197c1398ecd0dea0024029868918fa1bac74082031e53171c6424f2780c2018c64d4f21817e02dc60b4ef384ce19847908ef29e4b32740ae8c7e9e47326c0ae8c7c9e4305b47908c77023a07845fe4f2182da3c8463f811d03c23022790c69304ce019c3638f1f031e0944031816d02e2054c330865f043202ec164832b066a09cc37a8e810d121bac10185c7190a014c76a4f1f82d205b40b8815319e2326c63e8cfd0496018402984270176024c35a86890dea092c33082c91e3b0cac78dc33504f53bae3b886cc9dab09440318d0b197e350410c80bb084e3b32363c6611e39) (ReplayFast.packedGroup 6 0x3b4a0e3ca5305ca021c40f81c71931207e64f87d50cc21b1c40f8e9f125225bc18782d712593a7e3338716903f327c3338717103d24865038a66903f19844908928838f0b9452986670cc6071c1a2881e8fab199c0358067047a1f5240fca53193201541728c9d193e0924043866102b20cdc05d8a67103e2c141398ecd06261be420d87810dc6073c2f985e11959294e1728f191eb6327238bc1db04710b9604386610e2e3d9417281691ef20cba172c0871ef2021c38b8f650cc20cbc0b68c7503de0b9238bcf730e2e327c74f830f17d11c5e7b986190c1a3b3c0ef82d10e2e281c140892192de0c4c4904a07940e0c341898b04940f294c1878a068e2f185430281e503e215cc76786190c1a077c1688cbb1a5a3a7c38b856114851c5e7b9826f05261c5c1754e9f9ef22c0238bc3391d3e1c5a7bcc28112d53dde18889f6810f021c7b94f759d520ab27b9c66115593cb610386ef0f021b8c4becf1f062b15ec2f641458c6e141433e4087810e3d9410b8ebb1e123b940b48c7512fa326a043c145010e0c5438b87990e4e3cb468281e519760ce47bb4f2d828a021c64f821703f633cc18a87170f321c0410c8f2d13270a341564145810e05144c94b0383b6077c65d82191a09051615e8b03042e07ec6798ecf1902051410c8d0503de04746064f7188463da63488d1e9ecf347c2128d2e83f701a433081fa828b01a410b8661197607946828145187e086c679819504252c0e3308f6514a305a41994993857a021c10b8661193e3aec7b28333193605b463a897d9ee20b9608e8bf8810f25f404341fb8426084401180a31d31021e18a87170f321e0c38082e5010e0c3c4c94087810e0c2c10b866110c63dcc7678c9b03f6278e0c582129327181430a89e305ae0b641698b051606264c3168651055a16640d185731ee9278e302861514a6281c7b382df055a29440d181a70c5a194452185990ae50b96043830b052a0b9218acf690616021c177829505260b9614681fb1d9e3dcc1878f6713260b4c50341fb842e197c3308c9b00d6084c1088019004e06540cd8099014e090c12c826507ea325c64c8c9d195a328c1118055039601942128c2d0dce02043ab83f70d7a1cdc1f283491942103465280bf01260c545f4408783f60b944f18be9061e3de47b881db03ca2fe464c8c9d00a202dc76980870dbd3de664b8219193a3dde302861503e215cc7ba8a071486069c7b34f7585ae0b4c4c981a715f1278e172830b0cce198c189830d160a278c0f2834493c7181430a8c9705b608644f18c9d034e2f6c0f8857285cb0b944bec31317d10b9676782e50616199c30c860d0cc63dcc187897d03b607941688345140d25f64be82d305b6281a4bececf1ee6199c30286150cc63dd44be8a0705be29443168f77034e290c2b981f106893dde33286050c2e31dc156870b0e5e1e3c32984cd024213545128bfd14260f0c2494f758c0a186430a860d05a20b5c0f185730ba62be27b9c6050c3218543068a5305a2076c0f185730ba62f6a7b4c2eb05da0a4c1468f2d9ed23cb478c8bf91ee307bc0f48c9d0432325a796c217181a3dc47968c3e9ee3087c10d8cbb03ce34127b4cf691edf327c7678f6d823a3202767c1671d9d0516034865f0cc205140a38097002e01f27b5c0690cbe198406c81469ed319847b28f191ece0cbc0b6811d18e907b621181ec9ecf0b5c16d897c9ecb09ac12e80469ec70a4c18982ea9ec309ac7afc42f0be51e5e3cc87971d593d7664d85c71945395e72b8bf89eb709bc0238f5384d63d3621c85f29e6f15ec2f74ee58cc205b47724f2d81823d22763c097013a3b1a78acf151852052c6164f15829e05346284f13814a17ca782c16d059604320cfc28d033d3bfe0ab815518e93aae10180931dea1bb2618ceab186230e2779c65f1d0233d2777c06b04c619841088215042e062c7894ec18f021b8a62ccc7d18b204646024eab8446086c65a46a78f021a9a6a2c5c719b51abe32f84250d5d1a3602980931e5a041a023c08d0cbe1a3402386ae9997024c344c6b5010f1a2437a827a808f1a34023808703d21a44760419f855a067c1754aa98f321c5a043c68d010e023434986670c2a183477785971a8a32fc6658eab0afa08e465a8aa91de5351630a86050ae635140fb4eab80da198432f8263042a009c1fa80a51e09351632f8e811a8a3aac2be8ef317ae3bfc2b180c1007a34c41e1805c9ddf1a34023865f03ea3a04760cc85023a304a755c21704323aec67a476f9d023212348c65f1d011a3604380bb0d263bbc2e38eab0ede1094032808704960234348815302ba1a3410c8ec103d63b6464b4ec18c2a18342cb8be10afa3b64655468d8326015433082030dd61bb4344868d0dea1b8478a82728d230154125866101261ad435c86890d221bd43718ec11da53cd61568f239d521942777ceab0ede0154349842500ca021c1258eef1d7602ec0ab80930d721a44371811d180a07d40f48d01196a15f40c681cc9e3305a476c4eef8ede0154349842500ca011c043824b0cce085c777823903d2301405b8ed502a63b647914eef9dfe019c10b8eab0ede1a4c2128065010e198413182150316055c78c4eab8ede1a4c2128065008e021c04686611d5631f403582630422085410b802303163bbc05d8c7502aa3c4a755c0650496))) (q (ReplayFast.packedGroup 6 0xc6c7c9865f0e2e339c6948ca9104a33f41738efb1e4b10947d54efb904a33f40c98f93195201840a980510cbe024c35b87930dda081c76fc5c71f5520967c98ca900c2054c05280a3013a014432f8661042a009c0c5819507ea331c6a08031084a3ec238bc0b50d6605b4333865f0cc63e441a28edf104a3c9438b8cd719b6334c33b8fc499970cdc57747179996198c333816d068a028c04e865f0cc2062c0c68717042a3bec33b8cf51f8b0cdc26d8aee9997109c0a9805100c2024c35c87810dc61ad43c886f50cc6199c0b6834503960af466580a3013a19846798d0504223ef610b8276999719dc66583371f7a3e5a665c061084e197c5778ccb1f7b136c68548258cc6199c359816d068a109c7c981531932327c64e8677066e20946654edf8d6605b47c884271f26054c0318edf1932327c64e833719953e4621380b51f26197c7c8808719323ef47408f5c9f7b3e4c0a980a5014602740288661042a3e0c013818b185a017c0168fb181263e5664986b50af61e443528fbc9f23109c05a815300a201840498edf1e4a1aec3b887550d6a1e4435686b302da028c04e86611f2a19dc7c884db19ea08447c182171f6231027cac061014602743308cf304223e0c10b8fb1187d3e460a9850f0cbe05ec47d4f25814a028c04e865f0cc20f4c1fa8027042a3bca76fc427016a054c028806101261adc3c987350dda1acc0b6865f1d020184213876f19ae1c5c68f84db0bb7171c2ed476f8cc219dc17385bf15611c862e38a948d670c6c08e8f9302a6028c04e80510cc231d463d8c8f00c21acc3b7872118fa08540138fc1192a095476f8c93016e02b47c88c7e9dbf029430686170af612b41d14c939dbe0732390c11d014a028c7ca811d18f6093418d8c8f0ede1acc7c98c7500c2054c0288691190a136c2e380b501261adc3c986ed0e6a176e10185d507cd0c6e08e816f18f605c464086190c1a0b4405280a3063624b47cb8f95066e31fc3598f9318ea018412980b502a601442ed86e70eae1af404983df0d2232122edc253039a15f40f88c92863704740b78c7b0d663e4c63a806102e2320412980b50c3218341688153014a028c028865f063607342bd85db0bee31fc64a8e81190a109404986b50d6e1e443c986ad0dda3c9463e82e70b8e081a2edcf9318ea018464081530cce198c1378345103e3f0464a85db19951ace051809d0cc2062c0c9821518f90c6e028811d02de05c46408f9318ea31ec05a831b04a61b7c3c886f50d6609ec7c646b382de047405a8f9318ea018463d81711902094c0a980510dce1d5c35e80930dc61e0439086ef0d6602940518f2518fa064c173831d040e17747ca4f259f2605bc63a8061016a028c04e866104223e0c10b8fb118550c6e030825302a60294051809d0cbe198479286e70dc61d5c3c086bd0e42024c18d82e718fa085401383f5190a10947ca4fc38b8e33ca665c25500a202dc6654fc1814a028c2f94fbf8bae011a7dec39d074a01623bdc7950ef618027ddc21704013e5e32f86611f2e0c341888a989403197c3308a0115de0c4c5304fb985ce0c6a7dbc6a70df11c5e051809d0cc2062c0c987169f6b0ebc6934fb386960e6a7d8c02d029a01ca7d7cd030452333a7d6c24f048a34127d4cfa91f573a046a04fa9814a028c2128f9b1ac13e9e2e38d409f4b095c6814fa3866e09ea7d0ce811a3d3e7e0ed8cce9f3b02940518f9b8b2617da7ccc531088d3c96051809d0cc23b4c0e58f2518f93b162138ec49e433c840e74f978cbe198451c830f13e13e4e08e8f929f2b17cc64a4f939d9e3dac0918c4e9f233e0c615476f8cbe108c3b74f8f8846024a7c6cd05057e31fa360c6c10d953e2e4968a669deb004c0498ef50d151bce3ab86f29df7198465c8cf100d63bea7c4cf89195908a60ca82289f130b9c68147318f021cc27c3c25919a13e1606b8f049f07019c330822b04213e0612f85f29eff3d3c0494f7d8f263dee35b80929cb7024c2238e5b0d693de667882e71a092c160358e9e8453198403582290425294e5828a529eef09741974f7380c608027adcc8d01253d5618783389e87096410a4e9f8cc23a7a78cc7950e313bb63b886f09da3019c06182331dd93b2e7a1873c9d3f066c13082149cef03b407888e48d2b1d5c34a4e5d9d960622646c7710d752c1608f812917ed294e646811d183525be23284cd1d6d1a7e34f8742925318b4328474d8f2a1d32490c3c508b11e1e3c487868fab1af40494741993e3b3c64046c78e921d743cf42e58f2a1d020e9c117055d071e14682ae810f197c330808705ca294c3ea81c71d9e074c6828c8100a602ec0ab8929014602940b58d29124233cc10a86c7004e335c1fa82471a3e01942118ed4924324842f98d2e9243109c49049298faa3b42490c24500c609d238bc21519e5074e76786670cc61c5c49087d50cce186430682d103a61b1c0ed82d7047224a238bc7d50cce18643068335125224b416881d30d8e1c5a496c3350cc225ba0e3ca530cc2327c0e3892d066a25be5038f771cb91bae3758e7704e524b6331866705ca294c64f81c712430d1440fc6611241071e0e380a305ca32745298c9f0492021c30c860d057a074c64c82d105ae207c1328cad066e2c1433b8f3d195124a6330892912de0c3c496481f80aa326c79381931eaa) (q (ReplayFast.packedGroup 6 0x3e527e9c4db1a7602e439d8d471d8a0584030800f00a2198467d8fd199ea09440498fc78d721e043718fbb1fb60ccc15e8fc70592336a7e3c0511da53eee26d8f2d8ede351a67dc0a10e76136c6a38ec502c2018400780510cc23a7c10a8cdb0046062c12a80930d721e0437181cb057a04341998e5b057e347a39dc65f1d021cec67d806100a235047dd842f1f8e090c12f826904d6099468a8ce71a5233f405b819302be3f441ef8f2c9fa310bc7e5c0511f513f1e7af8fbb8e76350403080511a9a02e420e8f4d014e090c134826b04ca339c6948cfd0326057c7d4431b80a2198474f821519ce0654129831b198d1cee7a684db02c233ec030865f1d020994134825f0486029c0288cf51a16336c05b81930cc217b42bd8c930a162ad2221c73b08853ea618a8c929e23310411e8ee584362492764c6670cc201ac1088215015206547884cfb9d923f7467d8ee504d63f6a772cfb11d92047472d4ec982663ea47648ee51a513b26030866105ce33f40358e9f04ca3b2410a8ce71a82062c1298fbb1ebe35327ddc0510172107479b8c929f5333ec7ed826b09b63ea47d8c4350be53ea668f8ee584d63b927cfc26b0be533ee26d813300c219841738fd900d63a7c132821503163b247af8cfa9e2303141204ec98cc201ac1328215004e197c21a83f499f7014469d8cdb087202e420f82530bee29e62bd8c928d9710bc1ebc2650be50c6e04980311fa5003e05a831b014a028c32f800f1d023e6c7e8408d992a023469742058cee16f45df408d81a60b9c09d400f840a3e4c18d8b051e4e054c05280a300a2197c007817102de08cc7e0808d1d023f1c1eb86c90f261adc627809287af04dc09c80d305ce3202046cfc1001e05bc0b882051f260c6c5828f2702a6014432f8661011a33ec74086ef1ece034c1738a99152a04ec2ee86cb1d861e040a6841d07ae1a3c6268d5314f23c447cf4cfb811a3f0405180a50636003c0b8823302de08147c98b051e4e054c04b80510cbe024c35b87930d921bb439a8ec91d0204746408c8507c23f32046cfc7001f0c6c00780a3014a08cc77c808c801f3f0418d808d1f5208147c98b051e4e054c02880931df21aec3b887550d6e1e4c39a86ed0d923c9c0a9865f1f6204e409b800f19f60b9c6978e811f9a347a67dc6bb0ee21d546798cfd1a0619dc287852f19f53ec60a98097013a197c7d88ec91f763a040a5814d1a3e317c61f85c7008a0f9c1fb807e9f77197c33082e715322a547408fa78cee3e9a764cd2f1d920b9c10b813b001a08027d8ccf319fa340c33b817b0a1d1afe35f80929f3b0b9c794c5c707c23f2a72dcc8f09b6321218ecd6109b63b0a102c31b014a028c32f831d02e205bc11982051d023e6c627c11d0ddf32542128c8487ab2c147cd8ec6846708cc12782511f3634ba119cb0519e63e6c72d4205840a0c740b78f9306362c147938153014a028c028865f01261adc3c986c90dda3a047cd8fc7046604d400680d3040e3ca464a4233863a3f1c0b884ff05ce3ec2102c31d02de313c7e0831b160a3b1c0468f931e4e025c0288205084a1a4476f4205829a024409781310cc23b0c7648c4d083a0f7c1ea82170466354c5408205199e3c4437787810d1d3b1e77984251a05313e18e817106362c147638c4f1da3396c7eb4c4f863a3e4c18d8b051e4e054c02880930d6e1e4c376813102de02347c9831b160a3c9c0a5814d023a313c6158ed11f750c7618e8f9d1fbb04746474f9d863a197c26d8e811dbf04746424ec79f3a0c6a18ec31b1f522c147ec8f931e4e054c028865f02da3f6c173824f01263b1c35b87930d921bb47e08135001a08041038217063a3b7c6b0431d9f260c6c5828f2702a6014404986bb0ee21c8c04680970146136c7618677063a0cd41434fa9814a028c32f85f31d8a3ea2763c31b160a3f640b68fdb049e0b9c7c98f2702a6014432f80930d6e1aec3c987710dda1c8c7e08fdd1ac23a040a5814d1a8231ac62485c71d8e085c1024fdd9fb6093c17384db1d8619dc18e86650cc619840c0853d153d3f6e32f8d291d02136c68f4fd99de6136c67e4fd799e609446974fb1823a3ec27eac0931fa71ad43c886a500b13eee63e8c2b18ee3b1c0c78fba9fa30c6c5828f931f9f021c7ae8cac9f9b171c1f44fc786362c147e34fa58cbe19dc26d88fa9cb7093c7d24b038a62396a046c31b014a028c5818fcd1a0a3e6c0464fcd960602940518fcd1e8217cc68d4fcd86362c145818cf1049e3e4c64e82e71e4e054c05280a300a2197c04986b70f261b2437687351d02342c1f08f9b1a36171c7e5c2050baa0f921f0c24f05ce003c008813b07c2081a7e4c65f1f553da62de8ef29607198c333831b014a028c2f9808d068a2c143308f6916062c245348b0103fa340c679867719fa3f1e0b78fc5823a31f2581cb05066e2c0c6794f6986362c1405280a30be6023477d86630cce0d147c9815300a23da479386611d9a2c245348b010bba3e246974f69866e34bc7e284251ed13f167c9831b160a3c9c0a980511da93ec6694816f19013e4635a8092924b0cdc17389249df73eb41248cf28637029405185f306351a2604983370d1134662c38d188d670b9c549431b8d6605b418d8825904a095412b8cd6904b33b41298d2e86370c6c38bc1291ab90c6e05a86b302da) (ReplayFast.packedGroup 6 0xf841f18809027208041fb8071042e020c626407382be0814056806100a2197c33080a1014e10e441280930d6a1e4435686d7085635346a9867715320b9c67b8f9d04520854108802d19860064011818b042e06ac03982a901da03e4633443d8b862a5218dc7930e690816102843d001e199432f8663063629e62a18524868f01ac12c80a8863710dc102c0ad00c2014432f82051f562d646948cd702c23a0468f8f81104a17a404986b50d6e1e443c986a50e6a0c6c1a380111e520e9453c4fab8cbe107c20e8faa96b3057c10280ad00c201447c0882501261aec3b8875516b2339c6768fe38cee14c42874b598cbe3a04030815f00a2024c35b87930e6a02b43308fe3076a3f9c5ac82e715323fa46ae4b598d761dc43aa86b70f261cd40af80ad00c22d647964fe7874a01840af8051068e004453cca7907393f8e32f8e810d6e1e4c39a80ad00c219847f18fe705ce2a647df8fe99f9a3fa27f3c65f1d021adc3c98735015a01847968fe11fcd3fae02880930d6a1e443528059000a324a102c0ad00c2014432f80a1014e106c1028d2902c23a0421c8d1f104a17a404986b50d6e1e443c986ad0dda1cd418d800700223fac2ed8cf29fd719840978211187e085c1fe807686373f341f18cf307fa04bc61f4205883602b403080510cbe19840af8439104a024c35b86bb0f261dc439a87551d020c6c7f2820516b20b9c7e68a991fd319dc6a04b59887a199432f8fe70cee143c21f83e316b23bcc09784149fcf350467e83e3025e0ff4624420580a202b421c841b00c2057c41280931fca1aec3b887550cbe3a04102831b076a0e9435c87810dc60d1c0088fe7093a0e7c2bd81cc9fcf057c20d85131aad3f9635b87930dda1b240af80611d863cb41f08fe4840b197c6738cdb040a33b218dc65f1d021adc3c98735015a3f8c7f28fe102be106c05380a1015a018418d4fe58d6e1e4c39a841b0136028405680611d860f8c1fb83f907fa34e4626804900fd0c6e18d8d411f9a33f2289c6770a253f8e35a87910d4a3ca27f0c67717853f76668812f18693efe21e86630cca14fc056865f0cc2358479686b38a621aca196c42d015102b619680ad1f7e1a2c0564f679d023d9a196cfdd065a17a47cf80ac9e1317a4135800f1e1102b6056800f065a3db679e8f6c9fbf197c1fac06d07e93f7621b80ac950b171c556406f8cca01bc1fe84150cc229fe5408a850bb229fa196c0b506593f4e15f85c713ed3e76622812f19ed33ee36486ed0e6a33ea196c65f1d020cb276fc42107e73c1c76140c380da197c1fa834d07e6096c2f580a90186397a196c0ad001e3b7c1968f9d05ce19841ef8aac9fa30cdc5334f9d865a093c0af80ad00c2003c02880930d6e1e4c36486ed0e6a3e7467d8edf9e7a3b7a7cec0ad086e3bc47838f9c9f8f096c2f94f9d8cbe02b400784370a521274196824f00c2057c67181930e763f2c7ce4fbd80a229e27cecf3d19291cee0af80610e753ca6028800700b133ee173824f02be01847944c4f885a10ec6a9432d8cbe3a04056800f1e060cb479e8c4e865b02b4007832d160a3cf47e2432d9f3a02b47c18fc7015a057c030832d19c7003c79e8c7b0242338a196c06b04ae014404986b50f221bd400786611e7a3cac1968fbd04250cb635c87810dc61ad43c886a500a2009c0c58195039a072c2bd82bf065a31dc1d28cfa9f8f01ac056800f04b23eee332865f0cc610dc29280a90196150a7c1c25700c2057c007865f19a23cf421b8f8318f93ebe21685289f3b02b47818ef1801e3cf47784f838a52034c15f849d0d193cb635c87810dc6340c0358e9f19da0c2c412800f00a219847d78259031a08540e58023057a0afc0868c949e0f09a42f94f03801e10ec79e83d71f8934c6124825319a534be32f843b0a5212740af80611e7a0f5c668873b18f9331e21d8f808e77034c15f868c815b197c74080b5015904be12c8f82815b02b46a0812f1a521cec023868b801e3c1a1ecc25d1e0504be39d80ad1ac21094030805102be095c04986b70f261b243768735025e2c147ce8cfc825f1cec0568d61084a01840af805104ae024c35b87930dda339c0978cfd0b8e0b9c0c98206825f02b439d8d61084a01840af805104ae024c0978d1504a301ac12b86611daa085c1098195044a331a097c06b0d6e1e4c34586b50f221ab4056806100a2198412c8f83042208546248217031600b4128807307b204bc0094cfb806201622f5c06d0852032c05440ad8cbe3a0405645e98d2634ba128c02d00ed02b626d80ad1fa6136c1288cf50e763cb2128c73b1d8a01840b080ad0486014426d82591a1602dc04986b50f221a946a382631a3e19dc2f482510af6394c698803300b20ebc69f425181261af43ab87730bd502b639d84db1a8e02b467a82511d8a0584030805119f602d40494cfb8e76136c6a380ad19ea094400786611f8d02b639d84db1a8e3b140b08061015a33ec7ca40ad816e02b46858f83188117a639d84db1fa217a467a8fbb1fa73d9468f45e99d8a01840b08d3b0172014412180930d7a1d5c3b98d4704c6096468f8d0b0cee17a42e78ed49fa3136c69d80b90e76351c762816100c2003c02886611fa63e547e84fd79a76199433186610a7e14c454f4f9580a219840358e9f042a336c013818b032a095465f80930062)))) (q (q (ReplayFast.packedGroup 6 0x1cd430a860d0af6165c64983c50dad001e18a80ad000e33b46718bbe800f02140aa806100a20c5441280930d6a1e4437a843d015a197c2f586ef00d6176c2bd8007178600b632f86610bb200b454a4007887a018402880930d6a1e443528ec3000e394c02c8d39075e3572377c315087a01cc05686670cbe198c6818f8307f619dc1a28cca8bd733dc6a985db0af6030a2edc06b01261ad43c886f50cc20d1c64982bd03163e5c109821704e50f560c58213042e3b5218ac15500e6018421c83151f5a176c2f583d519ad17ae030805101261adc3c986ed0d9210e421e80ad0cbe19841738809027600341008217043608647e585ea8bb702140aa806100e60c547d6843907aa337a18ac439062a0f5c67943158bb6055421c843d04920f5c7798cd1062a0e94030805101261adc3c98735087202b42f985ed01323ef436bc4590022256a2f5cf511869176e21e80850cc2337c67b8d2304a601ac13282150422057c0c58217177110f6039843d008e10f404280731ec2343a21ec08500e6343c119842b1a0a346c05687b90dde3452119c08500e6343c21780ad0cbe198411983d719e23de421e4085810a106c210841d1d863b7c7cf8421083a3b0c7d5841b015a003c32f86190c1a19842f982651de63a0479e8d1f19b60b4464283f385ce0afc4f842338cbe3cfa042c07307e6011c1f980ad001e197c33085db010a2c1411985eb0dde2a5c1fd82e70e4214a22f5c3f3010a2c1405682330256197c3308a34810b176c007865f0bd60fcc41286d7015a01840288661010a17a466b8233018601ac2bd8ed51926085c4f1408587e62094030805101261ad43c886f50dae02b432f866117862a5c016c30f04f5001e030805101261adc3c98735015a00ac0038005005a0f8c5dc8c4d07ee085c04245db87e602b45ac8b050bb608ce32f85e919e63a0411945db960a0fcc056812b0cbe198421b83fb0bb628d25acc43707b2197c05683f30dae3a0441280a701420184028866116b217a468f8bbb1daa171c10b821119e52d6605683f3086e029c050866116b20854108818b042e2ee46768bbf8dde339a5dcc06100a2024c35c87810dc602b476681cb057a3e5a5acc3f3015a04ac32f866107f61bbc51acf89152d1bbe32f8fe08daf01cc1f980ad0cbe341468d86ef0dae1ee6007865f0a5212ac79546ef80e602b432f84370daf3f8468a43f39ea60fcc349c4391e0d0fce007865f08720fcc2f5c15f02ba1b5a1f9c3f3087201842f58cd707ae091c1ea8cf28bd70fcc12480ad0cbe198437784390bda17cc13283150b0e0edc68043f380e60184682815f08720f5c7838cf119a634c41eac1931f950c560308cd1062a3faa119cd1f0b8e2eea061c65f17862eec2ec8bb880e702b4007865f00e62c1412d823308360fcc1ea85f31d8a17ac2f484250186032c05488490bba21022f5cec5015a003c32f8661146a0fea061c65f1a9a34ec061852487e7106c210841d07e508ce119807304b62c14056800f0cbe19845ac8333059e3bc42f986931f8a2efc06585eb0152019c42085c70f7205346204ef188562efe08e8c8896b308cc039825b160a02b40078ef90be62efc5ac8ef11e412efe69185e9019617ac5df80a89de3197c3308ef09e43197c6818cf319ee19dc065884901513be621b84391df23c8409c83fb1e4b197c33082e70cee2a62790c4390856354a77cc42b19ed3bc61738a99101219dc05480cb1aa53b4621d842f1a9908ce0aa82328daf0f6479c8c80846708cc77c807284671b5c039825b015a003c32f82331e0e2d642f48d291d023eec5dfc6ad1a3d2d6612d8b05015a003c32f866107f614a43908a3585ce20247dd472189563f121fdc65f0cc233f46b08e8105ce1c846a0423380c2014436b807304b608cc04986b70f261cd458280ad0cbe28d41fd86bb0ee21d5427f80ad1fc63efa51ac6d71f8e01ca415c3fd10551b5e0398ef90dae10dc1ec46d780e62c1421c8ed1015a0184028865f01261adc3c987350dae0fee67985e91d02347c2e383fb07cd1b5e0398b0508723b440308051012602b432f86611fca176c36b86ef85ce2a5a36bc43719f9176e582865f0cc219dc54c8bbf05ce3da21ecc15f02c234a2039c00f0cc20f6403943479e42024a102c24d1da501ce32f8073040a106c7c08f66840b01cc00782051eda34a2102c20500e6348c0658cd7015a018400780510cbe05841a38f81104a17a404986b70f261bb439a8e811a3e1ab4054825919e6064c2ed46ad8cbe01ac7e18840868f081403981398856348a039c0ad001e197c30c860d00e6106c09c8f811d023cf416886ef1de21abc15f8a390bba28d209cc65f02723b147928d608273106c7c0407380e6003c02b8f3d14a501ce10280ad001e197c33080731f0204e46738cdf19da19dc0658a99109202a41738f868273057c0308051040a01cc7c0882501261aec3b887550d6e1e4c39a86b50f221a94056865f0cc23a0409c834705ce2a547d38a98868f197c740815f00c2003c1a386ad1de609647ca43479a9a33f406583468d5b057c056800f0cbe19dc424850f0a561ab4054825919ee1b5c1d2845c8daf14ac05680611e520f8c1fb845a8d5b032c7ce83e1829a3e9209cc15f00c2014404986b70f261cd437686c9015a197c3308d531e5a3b0c06582e70326) (q (ReplayFast.packedGroup 6 0x14a424e81070d861dc437281e7196a06340e540b583e6165a056c65f19fa3f6433b8a38810b02b40428ca2815b023404786650cbe198c056843914f2023412f86190c1a0b44332865f016a031c0548067082a087468f8fdb1a4620ac61f421d8cbe198417387ef1012203c4018e5b07b60afc66d40b58c32183416880070cbe19846008bf7181a395c1f940ad811a097c30c860d05a2001c332865f180a33cc67a8cd118fa031c15f84390152019c3fb87f5082a0f6c3f9408f816a02b47e783d71e7a087406380570cbe1a2c68f8fdb0bd21ab42e380a9011e23d40a68c3e8d2334a4332865f0cc614fc691853117591a2e79e8fcf1e4e1a2c348876f1f911a461738f3d018e197c33084250b8e203454a880f09b633ec05487930d6e024c057808f18911a2e1738f3d018e197c330831d101202a4047843d9146053462642cf9ac21994331853f059e354a1ebc0b5015a3c9c79e842b07ae347c6a08d4705ce19dc7eb43d78cc6199429f841b00ae0f5c6948ce71ac2353402a80bd1efa33ea1ebc65f09b63be416785e90a62171c5d642cf8cbe1984359424f8a622a4a10ec0070cbe19846068c13184a0b9c2e38a951e7a395a0a4c007017a305a05ac00703de3012047c0c704fa3d2202bc057049e093466b4057887a33ca007c1ef17f1001e330800f00ae02d4003826706660b3c7c98efe800f0f5c0038057008e015c1358fb0800f3e4c1eb80b50116023c02b8007001e01443308c99193a05240358ebb04c6085410b832f0666062c78b414980ae3d4c0a440b58d22015c05a800f0cc23c3a05ac0b5001e087476c866100ae003c121832f000e3264123833f193908767c983d700ae0c2c0038c9d1946326410e84251e1108760038ca300ca015c00780510cc2024c77786b90292326c3c0826b0dc6087419943d78d16015a1eac43b1e0d015e0038f6f0cbe3a041eb86c907ae015c00788251db2001c0078cad029232746518c9900ca10941ea816300e63cf463a43d5816e01ac00380510cc2024c35a86b90d761e443c087710d4a1b8c3aa86d718ea0afc1ea81ca8daf02dc003800f1e7a32a433b86d701ae31440938ca68daf001c0078f3d19520144086810f057a12740e58511194e001426880588d932c147c981488bb7176c64a46bd9a1633c42e38d1a87af10e40078ed9000e328c00383d7010b326c2e1808680af001c043865f015a015c2f480850b8e3e82042c057010a096467940578cbe3a040568057001e3b640078661029201ac12c82110bd70a0c0544149800e3f3a02bc0070292029c05080ad001e197c3308057085632920a4c1df000e10dc03980ad104a029c050800f0cbe19842f580579d9e052401180d9042a3a04003808700ae1af42e38c850232318a35ecc95023231ca02bc05718b117ae05c841b014e0284003808700a2197c3308cad1d023d746518229025e08440328c97185a085c049803107fa3d3c03b45db8b8e31f221ec25319a102b612f8f4c811b10bc7c04085800e003c32f8661193e33cc0348f47029101ce0b18165191e3b3c6544007816a001a008c4390151001e0398011008e0044003841b1f3d00460038073015a199c32f86630cc20044042802d011a0b9c1a28138811b001c042865f1ecd0216003808504d2106c2f94085800e106c00780570cbe02147b88d290a5212ac529408580e602b400786670c321834331808501190c5604182339e7a0b42046c08d0cc2197c056801105ce08cc0078ce7062a27c415f8c8f021a035c6ab812718d50c561738661015a197c16b8139866e2982046c01105ce1984056865f1532001c2838a9309fe1994331853c810b3cf41a282d101073e5c5004011800e01cc056800f0cce197c30c860d0cc60044762802d0e2e1094763806b1d3e3f241a28e811e7a0b4468f807d866e2802016cf411a350046003800d1de6108c7818cfc801b106c1eb400780e6001c023800704d602140068f5f0d26337a006c43d001a091400780070cc209ac19982bd010a01840288ed30dce1d5c35e809302c23b442f9400d887a0214003826b1ec2003c3308333057a0cbc19a805119ee01ac74f8ebb042a337c10b818b048e3c32003c43d010a01cc056806100a2197c0aa8007160a3bec04986b70f261bb439a800d005a01f469185e91d02347c35685c71f9a0f9c00883f70406085c10d8c3f018a020a03ec2e70cc2197c54b402d801a02140aa806100a210f40398007160a3bec04986bb0ee21d54056800f0cbe340c6798ef9005a14a47f083fa805b340c056849d0e42144c1fd400d810a05540308051087a01cc0038b051df6024c35b87930dda1b24046800d005a348a006c269010a02b4030865f0cc20b9c404813b001a03441008217043608647af8c67188a330c783804b013601f2046cb0519ee00b62178f06800f02140aa843d015a0184028865f062a209404986b50d6e1ae43c887930f021bd436487350dc6001c0168d2319ae17a47408d1f1e3e3f342bd83491ca63472016c0ad104a197c33082e7152a1a440168d4519d900b60aa8061015a0b9c09d80cf0cc2197c54c800f00a23b4c78f82bd005a04340464007810a05540308051062a209404986b50f221a9403980ad001e197c0038d230272335c6798e811d92347c04c85db1ca634740198fb500b1176e04986b70f26) (ReplayFast.packedGroup 6 0x8f4047808500de198c333800f068a34c432f81e7085a1494295813883cf198c332806f0cbe10dc53c408f8cce08f461c8337029a21cc2e788bc80eb001c3308c25180a171c1738fd080df003c00686630cce0d1403a81f303ce01bc698808f059e339a02bc6190c1a198435e8f791a362ac45338677125a08cc68a400d80ae1984132806b0422085c0078d3102be018418a8cdb1a16015419b80bb001a3b3218ac00f00ae0994789866700d609943308211042a065412082171a62057c0308007001a0c5421d80a901820c7460443158cc6199c1a28d3102be018418a831d0182004218ec007180202ec02a83371d990c5600386650cbe198c3308c091a2a030426d80a9085e14fc687853115ce2a4c1878bb280af3f0402b40859dca30d203ac6630cce003c1a281f30109015e007805719ea0b9c0038c131a16199c332865f0cc60d1419b8075018200f418a843b0a4a3b742a143158cbe19845308a6d0cca198c6a085030a7a298a03accf51a16199c3308f1080af015c217800f1a62057c03080070cce197c3318661068a01d46008cd119a60324173833701761ffc5338a6107b60f7c26d8a5b0126339c35a85250f2214ac22786d30312052c0a68c57186a011402e40758cc6199c007834500ae34c40af806100aa07cc18e82e7032601d418a8055085e198419b80bb14ce0f7c7d443d78e763cf45fb4075801e015c02a81f31a62198c3338345085e197c292852b02720c7417380c51a260c541eb8075030610bc3308a6707b6296c206844f1a1217b452c83ad1a310f5e30c860d0cc20f7c5338f3d05a224b203ac0071812064c173805502be018403a431d8cbe10bc292852b0cc6199c1a28d310cc233c419b80bb062a0c7453383df1a5d0c5630c860d06290c760af80610c32183409881890daa1dc435d809307be08cc503413980aa199c11e831d07ae0f6417381390cca198419b892514ce30c41ed804114b6393c20b43d9800e19847728bee87af0b9c0038661181230f40a68871043e07a465c431d82be018432f8cf1187205340588337049f062445e88b90daa0f7c7ad42018d76024a0f9c6630cce003c1a2806f03ce00f40648edc83cf199c330823d03ce0b9c0f9813909b63b9462441398cbe198409c41f38cbe198461e8d15029a136c45141e78cbe33c461c8cfd029a0cdc26d88b880df001c32f8661180a302472b82e70271015e0378cd105ce003c66986670cca197c3318661068a0cdc53084db00ae339a061c73b1eb230aa03ac0c3012501be007806f1a62199c332865f0cc60d1403a8057011f030402a815f00c202141738193011e030e35b87930dda080405ac2171e91023e0478d0f1a9a02ec7c7408f883a02f404940858cc6199429f865f19e233f467b833709b614c457340758cc6199c00783450cca197c20a80570cca197c33186610a7e01d417381e709b6228c549818114c101d633186650a7e33c461c8cfd19ee0ff419b8531158901be0038c0505ce199432f8663016a015e21d8a78801f1984007809d0146025c052815300ae327c6518c9900ca0154129806f1f9e32b4114812f0422109464b8c2d042e00d403a80af00e501d60038bf907ee10041fe8ca1194a0f2c22c406f814a3e0202bc08f00ae001c0f78c1280af093c412800f0146027430c86150c1a198418e82d100ae08a40978215004e01bc1ec8061000e197c6008bf7184a2ff45f78055057e109401a814d015e225c03a83db112501be330800f0146027402b8215004e008c00c8211042e1994097822903f21864306831d05a2093c0308153014a181430a86630c2e021420a81f30b2e15cc1ce83c30cba124c1f083d707e6030c15f8cdf00de3f721f9c313122e03ec78a43e19aa631346b283fd1cfd015e18e824f0c32183416881ef00ad0f660f985971ca10c76127800f01460274330816f07b20fcc1e383e1003200f410a831c87c3025c02e431d8cbe19841f082e7063a0fec792843c863b198426d831d1892171c0a688a887c3340c61c83e119f90fce0038c251cae30747928c05025e0f845f743d9801e05bc12781ef07b10b3e26d8f25059d0f6633186650a7e001c32f8c251cae307460b86770a622eca127cfc1001d02ce09880b28187198464480c31855079e3308c491a9a030e0a683fd113d02d633186650a7e001c32f86611cae30741278c16811f001c10e4057800e301417381e6801f015c003800e80af023c02b806b04b2001c1ec8c0d0bd23eec05a8fdb01850f66030808f0cc2015c03582590422085c097822902be0f640f783f287af0f5c52785d914ad02d630a860d01690fce003808518250f660658eda810b001c61284251802015404243d78cbe28cc52483db143902ce330889b111a0c3c44740ad81960cb2047c057087209642f94085800e300460b8bfd17de094c01a83fd016601ce7bf807680af015c0398fcf02be05741ec8f3d190101ce0428c9f198e01ca042ccc707b1015e003808f010a3f3c056821d0c32183416880570cbe198417383d719b632146a380550326034c15f89fd13ee19dc2ec8d4103a210dc29486e7093a1d5c362810687af186430682d105ce07bc0f3421d83de30320f3c0070cc230045fb8fd3184902b60428fcf0c32183404782d100ae001c32f8c0519e6334463e8d0300aa034c15f80ad086e))) (q (q (ReplayFast.packedGroup 6 0x125a0e6c6270925062631384988293198417f41478cc20bea0a1c66105ed039603480e4828301a40a1412f80d20502061c069028d02d632f84f080fb01ac03e40b386a6399a003c007184902be0038c1a8127001c5fc408f800e3082046c6eb0405021e03080d1029604d2042c6410cb901ce12480bb00e5020e79886ec80e70cdc13c403780c204ec01b820680af1494293847509dd00de77686cc805b1c9439c400f9da607f473c400d801a00b400780071826078466d81e9197e063468f8d311d9e321402982bf03961b7c3c886f50c3218341688d0b0256021c33386630cc20d1405d833713d209cc0fe821703f633d2007c08d03c207d40f48ecf00ae0234032812b001e1d0466b8d051a5a32ec0ab82470176063401b8e99014602940b58d291ee2324c2bd857d0bee17a201bc18d048e01940958087004a033c06c8c5f006e01cc64981cd07ba02ca039c0650af615f42f484391ca2023c691400f8cc6199c1a28ecf00ae186430682d1011a019409580871a62020c1ef83db01263b64051809702c634c47678057001e3dac05780bb066e02d4766400f801e0214039833718623b32039cc3d197233c410f803500e502ce00986950dcd02be08b8c5c81273b3c63f8c7702b202ec19b8ecd042e08640fd8c7c811b3b3c0038bf71ed6045c5f9402d83be00b203ec6611e8500b6003821d001a3b3c30c860d05a207bc016405780a6015463d402d8256021c7678069000e197c3308c0118262fdc02a825300ca056415f802d184a10942e38c0503f608a40978259042a085c5fe8bef004602bc01a80731d320f6c0b58a390cee3072016c06500aa001c330825f011a305c0a4841d01261ae43c086e3005a07440c58193042a3012016c25f1e6d0036003800d005a07845fc402d801a001c03e800d03c2030c17380b3001a2c1402b818903b6001c60486670cbe19845fe82390059062600383d51cad015e0038c1300ae3092061c00d160a001c0f08c048167077c006407d83c23032007c0bb1e8900360068c9900aa328c032800f193e34c464e86670cc60d140ac80bb016601f465684250d1101f664f8c99010e186430680c307be01f41688fc11e79030e03280bb02b2015434440b3801e003464f8c991a62327405d8ca300ca056402a8ca903da1a22047c18d017e107412380551f5101d60218e4e801b00340078d1f00ea023c00381f51819023e2f48cd70c2a18342cb8d2d0b7a32c203accd700ea10ec2f980a31a4e3cf408f8c8080eb05540308d29084601d4365842f1a0a02ec02a824701261ae43c086e319e6091c02a897c80eb05540308d05017601541238d290846024c35d87710eaa1ae43c086e309b6175c3318667068a199432f86611a4614fc348853115ce2a4c5d9850d0c6e19ec3cd87950e32170c1748e33052a072a037c5d9149d015e0038661180a0b9c542402d8432249a006c00d001e34c40af80610cce186430686630cc20d1402b809d014600b466d8d0b1a8e015419b80bb018635040b782d1190a207c15f89e9141a0b9c2ee823319e900b602b80a3013a198c333800f068a0034330802d02de01bc10882170c32183416880831a62057c0308075066e02ec40f83df0b7a33b402a8ecc80eb186430682d10cc2334c7c689f90166020a037c6190c1a0b443318667068a34c4037808302be018419b80bb103e0f7c2ed805301261aec3b887230b7a057c6768d03057e3ee2037c6610d7a3de47c5402d8cc6199c0078345001a01bc0f38cd3005a346c68a805500e9015e3318667001e0d140068d3102be018400386650cbe015c6098cdb1a16351c02a83370176023c03580c31a820624109841b049d062668580bb00c2197c6208085029a029c46188bd0a4a17742958e5c8187351c0af80610cbe1984762867701262bbc53686b502621e4436981890a5e34fa047cd0b066e198c33383450cc233d41738a6880af198c333800f068a003402b808f03ce030c0358d31000e199432f866303e6300421b821283e702ec19b806b02be0184332865f0cc607cc212822f0426093e02a806b0cc2029c119c211042e3b32117c15f00c202ec02a8425066e001c32f822f0a5212741eb422f80d6001c33080a7085a084410b86fc83e70cdc035815f00c2001c332865f0cc630940f982138a4a150c060803d00fe113c02e41f380aa01ac33080a7189e084410b86fa818713fc698865f010a029c29285290a5612740af8061066e02ec0618c35029a1eac0f940c382be018402a81f3029a313421280c283e7197c12741e78cc6199c0078345001a197c0f3833703e633b43578ce709b6207403a41f38cc6199c1a281f30176015421286630cce0d1403a842500aa057c030825083e702ec02a8d3102be01846b08ec509b6024c03e86b9057a1e0437181e90396063466741e7800e197c6128e57183a0cdc33b8aee811f198c33383451a62057c32f8cd3005a346c02a80751a2a023c21b8529093a079c79e8c7f1f1a034c773810683cf01ac330818b031a084c1178cb8827301540e6408f8cbe30f40578085014e14a424e873b1e7a31fa042c06b0cce198477e821080eb34c40af80610cbe136c33b8aef030a060c2878093191a1d5202bc6630cce003c1a2800d04da015c0378075010a019c060843701510216007800d0cc6199c1a280570cc2) (ReplayFast.packedGroup 6 0x10f43c78e4b101627f440288391012280440384c1020a119c2518dc91b96136c4f14a0189f21cba4fec06d099a12143f58465100e1b6440447bf85b61fdc4fe8a0103fa1efa500c01d002a03e40358a011b92047c6f14a0180d6045c0928dfe93fb007400a82db01f21fdc033806910e227f44f1814f022e36c24fec2db003a005407c8871013e027403382e706661eaa4f1c06700d2365c10d821f1bae07946e9497d8626391247ac21f04323712451c7850e06264a447cdbf0436383a438c871029a21c4033806b02963672439c06700d601a4098807111ea36e410c8db690df166415d484d898e20fe2328484907301b403484f5111d1f8641c80ef01da1f8241cc7a501e21ec23fdc63d1d291fae23184b5090912be40a87fb0fd61f14098884712fa13cc27a884d1072228c149806d00d203cc15787010e1238fc21e84af107e11d443780b5062621ca4bec8150fd61f1409888470ff6027c04e806d00ce01a410e846f12fa0ccc43783130f5525f600e801501f5256e23284c701e224b62428927855e249624c87448fd71fac3e248f580ce01ac0348db51c12086c70548a980ce01ac11e488f88de0872415c06700d608fa3f5c82b111e019c00e801500d601a416d80f90fd603b46cb8dd3043e3752447c067003a0054035806903ca0b6c07c87eb01da365c6eb821b1ba920ae3ec806700d6223c3ec830700ce01ac41548a385b61faa447c28104752076184881c90e713fc74e4825860e019c035882490e3019c03580691b6e053c6ea4853847e20ae0f2823c904f217c2e787d6904b0a0411e481f90a6172c42f481d836a08fa3dcc7ab0f711a6e34d879c901b0b0c350878e90070c4c41347ff88ba10523fbc01d013a04323fac47504391fce3198293055e17dc16147b99bb2053c6dd47ab829605346d0479980c609143ea46c586961b123cbc27907ea13dc3b3452d84a6059479d41ab831a06aa288c52d0a210106020805c8f2b16845a147938ba62f7a3c8c59f0b362cfa3c4cbdd0ba625c23c0c7970f0512a623b84a906ae18823bfce3103ed080e2e3820281ff012c07f477d8b8e0f9209ac15d01a604d23bcc06b04c602a23bbc5530eeb191c3104083848a09cc0418f72822b059c06f81148ee710dc1d0475588621d523b8c2f504191dbe18f829f02851dae1898eb2895f118c25784848ed313e40e6476788ea08ba080c0d9025d03f6080801701f91d960e687618c3615c23aec46f0e291d6e13183308eaf11bc0e6475586a60e721c5c5b3049d0e061c0801b07151d4627a846f0465139628484e48e9311bc0c44743861e0bb23a0c1c105291cf61bc81888e770dcc39cc46d03a11cd61b981e68e670a2c18882c28e5f11b4119472d86f207b2392c71b0e471c140e3472189663ada38fc30b04a11c661b985708e2f140c270471184c60cba385c5510a9e00a237ec46f04251bee31286748deb0c1433a46ef81e60542376c7870ca5138e23284e28dd7098c17a8a508dcf19cc20946e589ee0872371c04900fd1b7e01980b70762016236ec03d00fd1b6e28e8475042515060b380df025d14ee2a0866b0a751b6623a84f30a2a084a36bc34b09561aba101c2190405164601880588b1b16342c886208dab155c31046d386ae0d5431046d19dc204e2367c42b07391b3623681cc8d9715ec72846c9886e0e8a362c3c107391b0e02580d7057203e2194c24d0326018c02a8f3b0faa3b0437983288d7b135c09d46bb89fa19d235cc331053e39d2191c32301511ace0b886b28d6f11b438a468b88761a2a35ac2470afa179a359c26b1cc51abe21b839a8d5b13f4119469d88560e6a1a0c3410ce91a56013838489d7091c2be8e7b0271110e27584428d230d2c1d143298396081c15e82e30651148e21c85228d1f18a431182e08d1709ac2fa468988560e8a008c26b002119761a583c1070d18161a583848c030d2c1c3408d80c608640c7808c840709140c78f1d04050d461a8834f0c4117de3868700801f0154007408d848a02322f4c05519250d1e02a83468bb739a4256457986a639ba2bbc41f1f3115d61248fa28a27109c28945738c46399202cc05100b104d60308134839701540e5407780be01da101c063040504de03081368277018409d43e580ca0f920e7c055039d041e029810687c701941f143e780ca0f9a103c063040d0fa603283e8810b188c042453f8f121df2287c7890e2113c63ca86ce80271e0400944ef8f021d9a276c7810db513ae3c88f9089d31cbc396449b8e5e1c7a24cc72f0e15125e3ae875a892b1d743a844938eba1d2221ec75d0e8510063ae86d080771ddc01d43fd8eee1d921fdc7770e650fce3bb876085ff1e6417f43f18e4a1dd21f7c7250ed50f86392873c87bb1d5c3b943d98eae1da21ebc7570db90f563b88754863b1e4c36c43158efe180217fc7790c0100ee34e803a80271a3c009420580aa0812043c155010d0bee31f8eb885f301ac746420d80d6083217bc04b1d0908b6035822c859f01b41f7408180ce020215dc6250ae50a5631482ba84f301b41f8421580d60852107c06b041d0846035821084db01ac72442518cc20be2127c6230cb908ce3138494845f197c27542298cbe13b210ec65f09dd084e32f84e880ff019c03f41fb8c4a15e20f9c6250ae907b6312857683cf189c24d41d18c4e)) (q (ReplayFast.packedGroup 6 0x19846df4dc78c8e15543104dc59cea0944131820e9b7f0a7c50e4dbd89ea11bc0e68751069a01341c24dbb81d23a5a6dcc55103620aea6dac6530346331a5b7c62d0c5e2dba6d8c6450c41359614f83250285286e2e68a1a9ac3013c02581888e3f3ab4095871e9abb117c4fe4d5781e212126a9c04f070d35360788ce68d73050435c81469a8f249c24546798a0a19e2351c59f097a1a8c32949d3898a274a691c54b0bb21602495c5cf1255124e24986371a4535164d882250671348e23185050941345668a8e3896e7249c62b4b658c5e348a4d8c28b055925162e685cf1289246e2e785cd123525062e588e2927f24fc4a0496586020a7c18f8250928325942e985d1128125964b285d516c925b64b685d516e524fe2e685cb0b9e24fa48ec91d0baa26c26a0c4c51a7f03cc6734d3b84de08e269cc4c519cd34c62e88af89a5f17345624ce7925a339a696c5cd0b962d6a694c5cb158d349e23e813f045d348e2cd865093b326bc2e689d89a3f3a942444d1d86a610c413c4b9d8b962e7268dc5cb0b9a235268cc1b904711ae60a086b89a2b0a2c7ba4d1389fa101c21481cd08e211bc1fa46f58cc21bd2687c1c7055e0a2c4fa4ca7860e329a685ccc70ca5332e6658ebe9a1316844654d0587ea10a420c4d0382f622ea599c4d309aa2cca680c0a5066133f62fc867c99f7134c59a471b8e361bb631686ec99ef036407c4ca199422f9a67ac5cb17bd0ac614582b088a31144054496f8c5a25ba679c477005125be078896e8cf718e4188867a9803152c3178c0099e3071c75489289937326c3ce4ced86e216a20bfc17f0885339e3298ce38f0a31ae38182e518d5337e2ff848499b716cc64a4c8f8502323a66bc1ef0481334e2ec8b4299a317645e64ccf8bb22e52665c5d913bd331e5fc87849987172c45d4cbf817e110a390c4630e412b4e2e58ad2997703bc4b74cb98b96274265aceb5091532c63c086528b93152c2ec85c8995b0d847444ca98b2e16b41cd4ca785020902652c44f0a711c860798720994716ac15d4ca18b962f72390c6310e4130266048e38993f0df464ec1c303d9326e3c38928993324540798b98992f06e40f64c95837207ea5a0c4c3098a2d02649c1b90575323e0dc8240991b31ec4894c898b6a07ea642cc7f160132062e58ba298ff172c57d4c7d8506090263dc5cb121531de2e58bc697132e1c2e58b8898cf14cc6334c758b962e3a639c9df0bb2279a635cea50909319e2988d5498c7130c26289a691eb276c3cbc5cb13c10f7621283dc8ed718e43b54435886a1e5a447c8f5111d312605f827a8a5b01542964511883e144203bc631189100d601a807682bb05840ae4a1d8c4e28720d5c03103551e562cd879489cb119c2724577817a15da2bac0bb0ae9144e0b2851287f310741fc45ef82d617ba178c16b05e11fde32087f698bf0c4474e4c5d8cbe198406180251dae02941fa8169001908b6131822c904b0c24412426d84c209b234fc69f1c7931662d3824e98af03c43f54c51843201ca2f8c43504ca17c2627c1710a4931366268bd90ba22dc2626c5cd0b962d9a624c4b308c6129259ec4f904651e465a0879116791b7606086dc988b00fc06b80fa988311bc1174c3f82d6040261ec555005130e63168ebd0cf1179e1a5869c87f30d241fc83e285f3161c2f3419b83360be22f7c43309ce14922f6c5ed014e17ba61ac4b5097613045c64c0198021942618c4fd0311120e23284828f333a9c33c42f189ce0502116c2f104591bce7b986f30f31053e0a7814b1b7930b62b88c2b8c360622612c4fd08da062203bc22300ed11167658444839706340e54c218c62194a60ec61b03d9306e342853c982f064c2f4424d849a3d5a609c78112511bde18e86f6981b18cc7918e96900f201c0e34c098f0a1c0c74b4c0585ca122a600c2ff0f052ff62a682ba97f31c0c1594bf789fa1cba5f9c11d1b9d1cf623684fd0e792fbe3168678977f06345584bb9861e3ab25d9c70305591e8e3d18654975b03c42454b6d9f6e09da5acc30b05a12c161888e9d067213a43d04ae7823a048c6e64ab1848e17a20d0c61b0c3e068254cc29f152f0c141284a95831a095409c4a85807a030402e4027803600840138e3703a11cde735839c8bcf10e41ce43dd87ca179c1ee873682bb136c09d410782ba034c0834a7989ee0fac36d4a6786fe012c0f64a538b9a2882528cb710baa25aa524c5cd16d928e62e68b50946b173446c476f86021dba2adc70109320bfc3c7855b0c9d221644280ed01e2238a442c88501de26f2519c661060219d250ec46d0c921882506c6851ce51a2634483d0940f1924256492d8bf217ec49649fd8c5a193a2d4c54d0b510dde14e80f505290d9e1b3837700512096033806b038208fa368c6d100b116a62d485708fff028404a806d00ce1ffa3fbc0a1013a01b403486110a4e02d23dfc44f0a850c5618a843d09051e8e3c28703038d12be3fb82df095e1efc40988250f960b6c3e482930c661e8c3e687dd899a1f3e07889e28f4720e43e882db0f920a4c03487a30fba03b409882af1b8e1264082878f0f9e392c50087d293c70abc403c4990f1e194a402c28b01da0aba3eec01d002a0b6c07c47bf85be12bc3fb87bf0fde18cc036801d002a01ac16d87dd051603e43d480ed055e1c0438484990e8e) (ReplayFast.packedGroup 6 0xed46994b91831a14ce12381388a5f2e2c29785331a950e2620583888dc710343714b418a3614f24cec66f0cd205c429e493b8c52188c313899d0c4a24ec0d38b9116822f227b8c0430c013dbe31286270c0138ce26686250c4e2e3c2cd8b949a77191c16841f9861a38cc19c81f91a7530fe61f82128d2b006434a4f6d81d21cba7b5c4fd06f20732147c28f055d323e122820097df189c32f8c8e8103140c5f7403d807a02027b4c46d0e5e07340268f489ecf280427c8f61809a07327afc31305260ba221dc43b1f3d3d7611180b11cf53d6e37c8276845f036406e822e82b3056405e86be9eb310ac1d04f5789fa079a252c5ff094935fe6d4814d1bb535d66ba8129023a38026bacd75023e35fa7a9c02301f13d4601083849e9f135c0a0442988521162049cc5d01253d361df85e69e93035c07c4f47812e029422c4531802e14c27a2c16b025d020e0c78219010502366cf8d99011a3672298c02507090a9e29882a69d97037c7654f438226044404b801700b93d06218835307453cfe2be8a950dd20fbc2d148b7830a05ec45b4535884e108429a4ca38a9a328a162c05300aa0b1279ec0d702213ce60b6811296db02dc5b680589b6b36d40fd4f37809e071279ac68101091bb625c86ec9e630c0c14a4f2d81d22cf2795c0ef09153ca630d822f043a0d644af4f2789fa1062792c681049d17de31c85f68d3718e434d8e9c9e4301447ea46d781920cb60b8832c859f0efc36b407f818a10a4204807f00360b3a620c4f518813c7e05b80589e3b18dc34d81449e2f3a6c0e34f1581e63a5a175c28d05d53c4e27e81cc9e230a3417f4c8f89ea19d2624c307191d07fe1258c48806b02c401a400f83fe003a62cc63f18b10a16142827f0151100e27c854282a3100c0a8492798ae0a344934f0f83722ff2786c0ed038d3c2601f805c9e0f16bc1274f038ae236e41b34eff861219d21c1c04d07053bf6146838f81da278a0f9c2a3054215341c7836703e6253a77dcbe70b9a2dda3c0c78113f93be62818e9c9de7019c03684169de301a4036821c9ddf1d5436784129ddb042476184ac9dcf076c1684ee586f215c2770c54d0183191c0ea8e08810303040404edf8a9e0db42b84edd89fe14f276dc171065d1d8e23784730ec53b662a881b3057511de3248476969f134c5a74a7389aa29ca769c5150a79384e23881889c1b17ec33e4dc180d201ac73a488f911e384c6e082231c193b4618782ea9d9f10b42934981861a2602114c05704513b2e0b3810e9d9339642a7834d03d92fce7648bf31ae13b2608b81231af13b1e13182149d8b3f7c00644d99e321dec26c82ea9d8710dc1ce4ebf9b26047470347338c721cca75ec3ed08253aee4af821c8bef26c42fb8732901b18b44068ea29417191c4a7862093f727ec50549eb861e27aa75cc34b0e6d385e1a5829c963b134c70b496381c6188214ec29b053a00a24a7c2a1163924ee49d89630986253a721c0a507392c761518028962b13342698b1494d718b472147998c5a1e62505ca6b0626282a4e1c9c3163a2e3275bc377052a0a6c0144eb58c9211e4151862093df0c3c18889ee93f70c4418789fa9d67036c06e86209d530a3414589f29307228c494497792ee0c4c4c14c9b99362fba191c32106452e9e5cc84b5174d24d626684d512692c6626684d516313a9e15584889d4b18b474fc6311751295e316863314ad3a662cd89de9d2b18440e64e9186960e7a2cec59d17c5128e31b84a29d1314247444e8f89fe317a746c31106713a262338e8e9d0b25c40d389e49cff18fc3408eb89cf3114c22580a8987b186c2388e0896b3191431085538aa630f218ac6330629128e3a38e3f08ce1424251867d02062d62739c5090e3d37261b481888d8f18dc0828c5f0d8e128a38fc7850f061d3471f871f09bd32c63168cb08ddb0514376879c92d7174c2e5896a8de70914379455b817e092c76a431585160bfc18a855b0f060ab42b1864e86c70d8c1b08b108a1b08041ea850c99a333445e94967851603c415744519b92173c2e58966889311242284e6f81d2122a735c5b7010939a625684370a49249e078892692b70a2c4ad4e6781e2351a732c09b0a4d390e7218652963b134458e4e638b62021272ec0e30221116e052845a88ef11dc3104e5b88ce1404748475b9cea1d6c1284b7381e22dca4afc43304f12136078884c923b13346a6445f88be194a48dc91b12391dd6312854d0ee924f649e895e9caf06f40fd4c63972e173c4a649c3898e132c59c499d933a269c4eb84c31385267672b8c63099e267272bc9a1099226ea152c2a50285293631686330c5e29324e3c4d30982271a714c5030bb20f6c7144e1984a2051c03582a49c2f130426a8b228a6314bc2998e18854f385c2988e1a854b0a9415380289ca318cc31889fe9a0b341420b4e4f818a11720f9c1bd03e5392e31689e294a32fa42e78972928729442e685cf128510fe21f84cf0a6925b65f385cf12e125164a2896c9c93173c49145ab8c8e07542a685ab0b2d3916308824e9c1f15442a68736927b173c2e6893c9c1716643b24e098b2e10e41cd4c398a0a12e461c4dff83463cd24b0c5cf12c1375e32689131bab35045f34dd3844a26c23abc4f50ead37361a68e589b972f642d08b449b932f642e9896a92bf2d742ea895e9b7f))))) (q (q (q (ReplayFast.packedGroup 6 0x36ac0c5857d1b5a3d041cf816d1b4a0f046d384db07f2368a294c0250d91139e07080df084e10946d58da501ce3d02203c57b1b5e062e06f8d9702be0c2c12b8d9b00aa03840458023041e36740c982e7080e081c2e38da50316107e07080df004a0074015841b084e108413c8dab1b4e1124073869c880f018404580cf0de22edc7758f7b0276109426b8e811b49083e10a8a97041d095e16680e301c2008c6148c2703b209562c785950c41022e12a82571b5e092c0454257887209541218f9a84ab090c6cd82551b5e17cc6cd8255087236ba0b7c15b0a5105b61e2869c82cf108412b8f3a805736a40158da702ce107c6d5816f023e36520b3c1671b4205b418ecd9503bf047c6d4404180360172015c02b1b3e139c0f78d668057139c6b383c7012e077c6cd8247080e36b42738d67014601d402e80411066006400d802b1b32063436581390dc20c740d682170432083c6ce440789ce07d46b3400384aa000a1f8c3f505c61af20efc4e703bd094e1dc8da882cf36a42738d6702a6047c6ca816703c207bc0f48d971b36367c6cc806100aa094c19b80bb044a3b320efc1e11acd022e0ef8d9e8023007c05487790486099c12e8d9d1b36367c0318193002204e405b8ab10dd2022c1f883b70d6a369c2e384071b491dc621c83a28e4b0f246d646f78dee06b2008c01f0afa00446d7420d848a083236bc0e112c517960868d948a53107c58145279ace139e0948da88663149c29442f583d23662179c3531c9909de018822d81720162108c1ef1b3d083610c82768317018c60b408b811615f412686e907e2062c2e38da509ce3a020c5c30b0afa007c12386b50bca10842138da71b5605c410680050326367413186d71ace062c02c81cf0d520af434b8f1b066108362be824709d604e437483ef0e49062e37483ef0b4a04a4658400b8afa062c0318061001636746cb84eb05ea098c10b82108317091c02a85e9177e3b540c581931b32085c6ce822d0ee208341798dc4800715f400187c289cf05540ad84e6880f10c42be87791b3a064c12684eb1e1608643528d991a3a101c6d186df03d2359a273cdab09ce365a368c1551b2d000e001800b0da11c962e985a28d8305540ad8d971b5612ac08a41358e4a0baa083c1070d8204d217cc3c105f11f5e4e187d389aa2c523e8c4cd09a62e1a3e5ca4715fa0c3455347c98f9228141898a648f930c4418789f48f8f38e452347b394060c4c5314389860a1eca085c10b140d0d3602486250c4e0d341c447c384aa3faa3dec0491edd1ece17e816902851ec607880ef11151496187831113e5015e292805701511eb60648f088f530c444f547a7952228c41868ae483fb11b46d8401f903e209c2cc801f037207ec1b881fc803f20a400f85990b3e3c3c42c44858376328a0fec82f0b9a217a036c46309661212034c06d00d601a40a381490ce6187c10e407183fa01c23d2c06700d62072038c06d00ce01ac03480711b8636dc1ed8131101d053e0a78d7e8d730dcc3b087688d0713f41bc8ef285ab0dcc366422989f21cd207dc06d00ce105200fc01f10d1015e32f80a1013a01b40348228803f1ff4050809d00da008400e8015003e01a42cc82d50e6e0e8c04286630cd61fdc02b80fb0d6e1f6a07dc59900420b5405083a3010a1a0c33187f70cda1ff416e82d900d6027400e809f0d72019c4298015003a03ec3d687c90f661f4c3d887bd0f4e256c3d242d5814200843d4839b0c7e1ff404e801d0b321f0c41c846d049e39a43358f6905aa04323e1c2d90f521ff404e801d021a0254050845d05ba005400e80fb012a01743f087c315ce0edc41447c380ce01a46b68d67029a1f0a3dcc06700d619b411f47ad90e21eb40c287bc8f530b7c16e87a88f67027c04e832f00ce01a443887b90f6620223d4c7d1072a18fc05080670042007400a87a910720bec335866d1f023de407c82330e6a079c30d8ca903be027c04e832f00ce01ac00f823d0fae3cdc3e587c705b21ece3f887ef10011ea63e883950ffa1ea43ef881b1032249c40047a98fc61ea40c0880b106a249c41d47a98f661ec449387a88fc71f8c0c087a48fa316643e880a1004219b42b947d1813e0274010801500d21f441988e188ffb0284010859910d23cd41cd8e7f07451fc63fe88030fe11ff63f7830d0ff91fbe18783110fdd202640b81fd10c51f4e40481fd10811f4614f8dc08f9b01ac034829f05f91f2e033806b111d1f263e587d10f921f344ad87d2906736642b18da28fef028404e806d00d21fdc792824f0cd608a23fbc06d00d2184441987f68a4f149c419c4f304391f6e2f688448f8f205c42488330fb621cc3e3484590b220bc036886d1096217c71488449f03028404f85f29eff19ac0424f7d80d601a418281469e8b1d543678414985713f41bc8c2b0e591b96012847b0dca3d141094f798e2a0dbc2388d04854b0c147ba820b05493dd6014813f1c31145e1f58517042532761bf8c9c852315440d9872c836b0c240da823881d70a4407582ae993332644f24d4b8756352a257c60b0ce237042574bb39d32276a3afc75f176617f42b34f23817202dc68644298c663c8c4d84409881203142144b198b962c627b9c6271ee63dd407688e69eeb189c31489c09ee7188c31484cd01e203bc4444d4b9a6e013c7b74bc9875e) (q (ReplayFast.packedGroup 6 0x3236fc0c50dc5156e210855a8d4718c435146d18c6e3a22365c4f71d791b0627d87be8d7f153c70746bd8542371a35ac34b1c25179e5908b310a0a2caa20ac0b30bce105234fc59b19e119de0258ea08c0b03e407e804d0ead0d0e02981630fa90cf619e83430ce917d627d844f06e2104a2f9c17b030a22f22f2c30d0bc917a634883d08bcb0a4c3fd42698b6a09a22e3c3710b3b16d464a45958b6a04ba2c7c72d0c363daa2c6cced019e246a22ac62508a914a627d86f48a4f16bc042451381de1a7c0364511860e0a0468c44eb97c617645f344e789ee0fb41b58416885f10bc22e44db80c63aaa21ac2d301f9108e2a68db0883f0134302441b85ca3a9c3bd440789a63a8a1fcc69b0f361c0c08b81c687eb1adc52d43f191463a8a1f4c4cf1d450f9e187814486c7133458b435f86c62c6c1af8b5087af047408f8d6887ab03b407888b487a7264c159835981da03c4450434784a6155c749801901f10cce342868105c104be1b881fa818704bc061816b04250236212808c86631b4c1cd40ff857203fa173c6851465020e05d833705ce020a194c0dd19e50c762e885cd17b50be661f87f485eb1c2c0e081ec85e70c240e08eb6859f27bc4ff408b81160b3c2d0859f17ad0b3e2ce8bdc857f0d6472c42699e0636e438583671cad09961bd8c3084bf19b43398b4084b318b45e1425786121d02129c025003603e2126c0ef01e2220a116c22d01de03c4443422d91ce03b44e042118422237c07689b8842303bc0788880840f30d410384cd09a62dea103cc35174230d42638b80840b140c5cf41df955a244c4f08efd17cd0776145838e839f11b47b541bf81e63abc24541938c523bfa0c5c6611eca0cba0b6c36f1ead0586307871882bf119c739415d9d363a7209dc5cf12a5038e1898293020a130440640df837e03dc14a40cf8372328a05ac40b1b9902ae06c8140801702ec005408d86921df2045c7910f2a2d2a015c2991e61000e001852680230d2c014400f831a00c411681ad07ae1aa2005c24b1e75000e10881e903ea36b40018daf003e00446d380c9005610ac0548d99001607d46d68243017615f40c6813909d63b0410c86f91b3a15d41318da0800707d46d6801f0022369c064802b085602a405d826f000609a4132826b1b3636746d0833703d236640468083001e0af415f85e4802307d46d680030056077c6ca808b0dfe0f846d483b30aee0042045c0030aea3c146d0403786960be2008cdab0956043a005c1e11b35000e18e808b019e009406f8d9700c200dc05580031b5e097c135826504d2367c6d08d9d1b3602ec173805500160f546d583f91b4a05742118ef68017000c0c58dae800700dc0018d9f04b2096c6ce8d9b00161b84008857b0499004601b80031b3e096c6cd80550156037c6cb80610116002c2738f7b017a369c12e8da104b2367417380e10292029c01283a3073a039c1e28dab1b5a19dc2be8aaa8017037c6cb80370006367c12e8da104b23674173825b1b36064c05580a70116033c0128bb71e02081c09d85c709ae0fd46d240038a4e037c6cb80370006366c1338da104c236741738da1066e02ec04181dd1b31000e05d80ab006e029c06f8d9700c200940058dab084e000c6b380110af615f4392839c802302ec5df82f4800702ac06f8d9700c2022c01b80a701c603840128c29184e000c1d28e6d04a636b2001cfeb1e42000c2bd80331b5a1b146d1400b81160094015800b084210942738da71b4a15ec25582cf05e605b46d18d671b5a1b7c3528f0b039e0af4089400b80aa02ec055803701be365c03080e301c2022c01287d50d2e002c2ba8da0801702ec0538099001636b40fa80108157037c36840119ace00ac6148c27002212ac6d68589074500de05a8da5040a36bc20f80df1b2e0554030808b003a00ac01b80a90156095c6cd80550d7e0f8405a8da5040a36bc070802502be15ec2be8f41073a36b407383a5078a36ac2bb8da682bf095c6cd805501be365c030808b003a00ac01b80a90156080477580b51b4a057c6d080cf004a0d1c15e83f1066502d61028daf084a00740158037015202ac0af8da104ae366c02a80df1b2e0184070808b019e02d408480e7066636ac17181611dee057205ac2051b5e10941e9801d005600dc05480ab02be368412b8d9b01be365c071808b019e00941d1857b016a0cc46d54205806e17d40c5cc2718520384071858c816b01540308161068e080415e8eeb06660b8c0ae403784ae366c0c583e91b3a064c20d815f1b42015406f8d9700c2038c081808b019e00ac21b8431087236ac05a8da51b5e058426d85c70faa1afc2f4803706523b8c016857d040a0f9c6d682db0b6627343f98bbc831702f40c543e982be36841f482cb0d810fa621880df1b2e0184045841b04ae366c02a82011dd6033c0118da5042a0b8c0ae84371b550f9e20d8025002e0fa41f3834907ee368c1c283c30a4d057e0af843902be038c0708c29184e16342fa815e87f310d43b843d589561dc20afc01d0056057c05580bd0152062e2158da682bf36bc06f8d9702be095c6cd805500c2022c20384e704020f540c5849d01be365c0af8025003a00ac2558dab1b5219dc289851109ae136c6d38da50d9e1124741418b81be365c030808b02be095c6cd805509ce1afc01680250a52) (ReplayFast.packedGroup 6 0x380a056c337062235d444680ad0c92096c16841078a363b5c24e80fd026612ac083413381fa0d6418781331bd2060c09183d59e6a07d46c04359917222d41ea838a820f22741ac8dcf1bd2376c188810687f323ec457828d0a7a14641fc88eb08da1da43718a0101d203e415780db09321e3c29c86210a82021448c8e390caa278c44d862f12220e543ba88cd0b4224322a0c5850d8914e631586410ca624621fcc7b107150f4e2568253078203e421b80db1cd9063e76e87c8830723e464c88e9071622b2099c62d0ca61e1438183d302660fe445041338c5a194c3c784e90f0a3c64381828d061e071c2ed87c91eaa0ba453580f1042204cc0c1850b0496063c3d784d90b82136a1c5ceaf107d0d9e45c88b5118225bc43d42f98ce619b429e42f186220c3c4ba41df9302262a0aece0d1da1039e0ae82d901ce14e428a84ff060a0be41c58309060e077c1b382f10f960e545b785790a822b0c2628ac48a83166432887831c7e15045dc871a8af329d42628a7a8a8326145dc89b685e31f2c2a082f1158606044674541958a15e453d42f18b321a7c6a082f086cf077c07385390a2a13fc182815d05f20e2c23a86731de20c2418385411db20d9c2d487cb0bdf13345a745a985e21f2c5b786530f0a1c0c2f78a5b1e1a26321b3c6670b521dd415183668bdf15e40c08a7a8af31e543e4871a8a8331340efc0e70a72145417c8309060e171c0ef451d97a2131c5cc41df91ea1df42e58913172e37545e740e78612057429c851505f20e2c07382d903bd0bc644f88b310fa237446d828d0f2d077e3eb854081cf14e428a830905f203f4182815d08ea19cc77886710cce1b943e180cf0d7a0b643eb851d03be0e1c4a78029082e17bc07341df85b2033c18483050ce6005c06182f1029e31ec0ef451d82ba1f0c0ea84750ce2199c0678673060a1b9429c85150a3e14743b882f91de208dc542807900f607dc22e8387129e15e437347c38ce60c1437285390a3a0e720dfc361037d1e5e31687c913c629d4079889e8f2b26143e489b68e4b172c5ba471b96c623746a08b528d3f26344c289b7136a0c3c3c045db8e361d022a2c6710cce09541684541936608b45a88ce716ed14e60ae8475060a19cc3b38541140d10c62e58aac880f16cc64943f986b2339a0aec38b060a0c1c339866d02ba29a41fc889f03023b4c53d43f98cda19cc29c819e86a72a2c45580f31311067e54d8181115505762ed8407060a0c1c33982f907160c241a98b0907f20c4c561898d1166067c07984ff02ba071a1fcc4070b8e0c143398407019e29e4372839c86a70c1433985db0d3e101c186819f09fe0fe428a835317a50fe6186829307f2317a1a9c673060a101c2ed830d0d3e067c27f835318be1e6c3ce87030a1e15121a9c181122d067e23a8767042604ac2a0819f095a39840d18353086239c40f683c105751b660c0887c8d3f0c14184838b0d3e0604443469f8ce619b44d9853913a9176e1838a09060a0e2c2ed81811131176e339866d0bb63b4c50c45db8ce619b451f85398dca1b6428a8539089e176a203c2f907160c2418283070ce619b4203456795123c544534407880e102e67a8be8880f321423a840709fe1d9c109812b0a8212b4322864106a610c41ce85670d3e172c20589e08d3f1df46528b668817172c20587010f0626c42b0892917cd102e554840b1559159e5138a45113227e44bf8a4b14aa03cc34f4407880e1e6c3ce87030a1e23d41f985458516074c399440b8e821f0a203cc5f07e729142e58a4e85f311d433983050cda1e5c35b83f30e5e021417c85af0ea90fce3cb8bf70f2e11d4182867305f21f8407486490e4a29e437286b706120c1c33886670cda073476986051ed2176c1ad840b0eaa036c75a851f03aa15143b882d10e2223d411d81a305661c1c24c83f30f1e101c3ca8be71b96159a203c5cb18ee2f742038bde8fc30c2418382e08fab01ec07c41df97ce2fa431681de8f2f19cc3f0875101d219b476987d5010a1c941c58305060e1f2c3cb8a7d0b962a023cbc38b0f2e0c1c3f18ac711aa06045ad47e3838e12643c7838b0b962d941ca8b6a8f2f0c243cb89ae8fc31c9418286731b7a11d417c80c30a6206223eac725060a19cc23a81cd0ea20be41e08dbc8f97236c567818116c11c9623a8673060a0b543ab836d06f21c94397477184fa0a0c02b47258ee20be22f9c5f315e205e4480438b87161d4423a83050ce60be4392838b07ee0b540e6836d0ee3257c2edc4750ece15042ed438b8e4a1dc4336864107151dc62e683050f962ab43ea85cd07ee0c1c339866d0ee2245458381811da62f423b8c307172e13143b884ff0a2a2bcc4818bd301e61f7e78b8bb88fab1f543ef85cd172e34fc48947df8b9a2f9a3edc35b037d1f562e687cb861227823e4c30f19611f0e7b1897e8f7f242c4ed8b8f1a7e2f723cacaf9030a2f123c8c7c90f951df64858afb03022f1a3b8c4750ce6347410947258cda19cc76987248e830c3c17547258ba22f1c485830703022bea38ccd091215030e061821c8943119c28484a08dff0c4c74e46fd8c6618b451844b189f214f2249c4b1092519e631b867883fb189c0fe46e587da1b9213bc3b704ed037e18480de8de313f46e4451789e6145a374c4f50df91b8e2368f66887310e432f8e811f3e))) (q (q (ReplayFast.packedGroup 6 0x3bc03a8309060e041c0bc8990820f05ec077c30900ea220c183818510f503460a680e706120344077821081a30c2403a80d1029a061c1838185131d03be068830900ea05340c384c7020e0c1c077887b0462222a0c3c24d137505de2e689ae82ab00547a8414f85de053c270850315b50346078814d060e2b5c07680d0826f28e45cb40d181a2134c03a80e90ce61cbc07888e081a3041c146807501ce085c06881370f76241c187862d0f923a8c535850b07e2176c0aa87850f1e3c6426c84e905d206442dd8f55048a02ec26d4137820e039c03a80d10462245a068c28d0f6a1edc47988fb061e1f2475185070bb605dc0c387850f1e034409b8f1909d23bac1748c8f1ea9096e06787188463140c3e4415d8b42167c47e80cf11fd041e07486730e5e041a0a6c6731ed901fe45f80ed132901d6184830700ea01fc170412d823e1cca041c7010a7a38fc747407f80fe096c0a6407f8ce619b476e8f350ce619b403f80db0a7a14642d786c480ff0c1403a830706560534041830900fe0c4479a81f501fa04940948d6e80ff3cd403a814d01060c1403f830f13da16dc26587a880ff0c1403a814d01ce0c2409680fd00fd04b6069812d12f621dc4bc813108ca137c3a9849509361e7c0ae412d851a03c44488a2302623b4438e849b092a1e8467e84de80ff0c1403a83070656053407383090ce619b410b8deb0a363b5c6ec836713e21fb44ba888d13da04b423283d30e021c9c147833902fa1eac2a1807f0462379c6f089f707be1bca1e9ce3f0e9619fc26e85bd13ed0d9e0a6807501ce0c241b3889310ee071c38087090e0638fc3a5843d0e5219fc33e8f550c6a2244125846509ba12242de834907fe0f721b3c1790299042e28d810a85f3047c6b5423b80ce08ea175c5cd136501d603a814d01060c2416c82f905d605e447584cd12310d4e3d888eb01da2712175c083024a01d40a6830901060b6417c86730cda3b741758353099a0d660bc887e86a705e444442f98c9211b43718a0101d203e406b84ad09fe096c12f82eb8fbe09ae0bc891484bf05e4443425b82f2245a121c01d01f101d616c8305102601d211ac70b06a501d618383050106097c17c86730cda150c28c84ff0c920c24333823508da1b8c50080db1ed203a4129835300ea253c2a083bf1ca61dd40ea854506163ddc0fb81a3048629cc7568c130f36372c38185cb0566261a121caa50b962aba11ac3050106085c54584cd1565063e03d8e5e8307113c626414d8cce0c1c182814d031e08d412d866d0ce60c240738183140203a406d86e3042e090c157870109322aa43c7826b06b22304576882305d50d6615784990f1e1c043a5892911862bbc098853d09fe137c2fc895884d729b4494893084b70a24145828d143a27a2121c3070ce60c14184814d0306085c121893104b629942d085d107ea2962121c01f060e0c14073814d140203a433386730612060c0c7823501b61b8c0e387011552090c1358aed05d72c2c09882eb13f60d4e50e834b129d09ae0a683070106096c13586b715f60cbe2e88acc84d71354560425b8b3208d464942438b320c1c4608243192622ea121c5a10ba222c435b88b2846b08d40a680db0cda19cc7298542846f09644ac4235860e1534642418f86120c1c4ca418381b611b43208f351ed20f041a584ad1d86169c642414d85f2020c0738309060a0c1c336821709fe146c76b814d15a213342658aed02a339ac55d414d81fa19b40a68a5d131e22d4098828d01da060c56c84d5055e2ae438087090d821d2c2008ac302a213820c1c0ed1e6a04a40fa8d6c829b19b40a688c309960d9c73588b0829b19b40a684cd099624c47358a58829b11940a6414f8b862b520a6c9950262137c07987230e9d04660dc8c4c820f0c24182835281a725d444680f313d902b6027856f0cb9020e18486730cda020c3718a0101b603e406b80d9015a37e42a18075023a35f2056c083061202b450086e301f2035c06d86730cda150c03a86df029a0f5c6d9408385f212ac18280e705f2146c76b830901fa02b424e83070ce619b4041832b065e097415e824304d6150c0a7807f020e376c6e78de51bee37bc030815501a602ec212868c81070be428d80ad060a039c76b830901fa053c1188237046a020c083c14b022e37e2041cddb1bd237746f180831bc9036e2368768815b039c1848305060e02b4445866d10f221ec33986710cce046444486411e6a036c07e846d0ed21b8c7b483d281b7041c06d41198ce619b40c74107820628044408f3505b221e443d830f065621dc6f482930c720b0c34d85b303d61c3c26c88850abe384206dc87910f60c3c06d832b1bd2380c08c83d505c1036e43d853d09fe1f2416c8888815b039c1848305060e19cc33886670cda0fe417c84ff015a0c2c19580db19620b6445640db8ce619b417c83050cce19c418480e707f213fc06d87c9060e0c14056832b05b2245206dc6730cda0be428d8307060a199c338830901ce02b42a1832f04ba0cac388835908da1da43718a010dbe03e411d8eb5117a15b466140ad860a039c17c851b0a3219b433386710ce60c1c18483f9042e150c083846d0ed21b8c500807501d203e400e80d701b602b40e384990f1e3a8c0c188c10c823cd42a08eb283070c3c09940ad913a02b4099cd81023a) (ReplayFast.packedGroup 6 0x75421c801f03e60e4a352c6a501811c662ea8b788e23247416b8ad70dcf05e447343ff8b9a2c420a8c4870dce1c440de83ff0b3e1c640a882d30d3d1c6616989a487ff0b4c4ef41518c92007c1ff826902120542388c4870e3206e43884719890e06f42cc81fb06b61c642cf8723099a1c72391c62f0ca61e141728bad0e3b2c6c38dc12f026d1c6648e8b948e231c442668c628dcf121c3738e35090e1b9c0dc86fd0e23353463146e78dfa0b4c24385990dce04bc388869f8d3e26ca388c6e7090e16640978d4d026d1bf626684d317151b9e24381bd003e1b9c30d854f0d761c2c0d882d30b3207ec32687d70bda013437e8b1b134a2d345a280f119a637da37ec59f179a277c5ca86f39a82243a373c4870b32324c0de86c10b3e17d65a285cf127106f6312854d0b560e5c21c8eb50be906c60de81b1005117d600f8599194636e40de802887ff3a042fa43938a9a191c312859707260ffa372c59903f51b5e2a785510af11b065f085cf12d10ffe3238fc11f3e0ffc69d43418a9a21ba19dc33b06811a6e2bc82f28b871a6c2cc8edf0c4a007c2b8861b0c2a183c2e146bb8c923bb2352c34b0ae11a7e2e689e08d37007c2cc81fb05760dfc385468d86f21d847b5467f8a9e067a33bc4c1099a2df232ec6b71a5910ce2798674843b310421980c388de13d406180d90439191604b8e648c73189c3108665046518ae313865f08de1882302c5db005117e63138e3714150f461ba83d1007e079a2f5c325064e02a22bcc0f70af1176e7b0823288bf18b4281845e8b8719dc0c444eb8b4213aa2c2c9a90b4227722b6cb1f0b422e4a2aec42b0661121e3268585090e1574045859b0c9a15b448e85ea8adb2e5435b85f88abb121c2c283950b4211f226dc5cb172d121e16b8585090e166c57f84a382f2243a243c2d70946121c16981791329128e16b8487094605e457144a3898216142438ea50bb5121e47885c30b0a1c6471e87850f061c0c24382d3110d121e260863103aa191c154848711ce15b426d88f711560a7c251891689b7201c26d855c890f118c078863118421e1417284871a1515764c9855d1e2117e62e88e7c8bd70b4c74c45db81da176a2e1c5c30bd60b5c0bc8af28bd705ec2e145db8ac2342a0c5c18b1d89170e16b85c19206061445f44878ac6121a2ddc4d309822e7a2d4c5cb1749161616b8afb02f2242a2bcc0f5005115b6279865f0c4e1d743a8860501b23ca475945459d960b422a0c30f14d514e628284b90f31147e4858b8f1a82276a28cc28b1bfd054628a81508a1713ec2a1406d829601b2283c5e70a06142459144eb8b962d22270c1051e39137623e8b3e89b7118479644c388da2d6224ece370465125613e85ea8913269c260899e88ff134c59b447d8b962d120a6cb3f0ba624e2073c14d01cd10061b48f1287ff1b5c08743f9838209021ebc3d705290fc61f8829487eb03b44ac43f18c3e2cf21f4c4f50e910f7e792861116790f7678586a51e3d0f5e30f818883a70a2c31c83110cf61e6c3ce87030a1e074c16143d585162dca072c46f01c90f4e1bc84fd18590e2e2d88373049e19ac3b243678c4e3acc2478676865f372c5f342ef80ea0902174c30502850a3e31886fc851b11f423d802884b728d44894259891e11fa122ccd1179d08c628185011651084631386ba837f38e4720867a833f3b0c730415d8a3e1d9a0a8c4750959053e2108cbe8197032c22e414d893a2c7425d8b3881df13ac5f540e7963a2c9c2688ba081a31da40f3808588e603e203ac07501a224540bc815080eb05440c280e700ea19b4339830506120534042815101de053c4798b83152639ac59584cb037e067c5d5414f8cda19cc042815d114a2a1c0798e6b05b229bc75484cb029e0aba0aec6410cda05e447080f1049e0e2c26585b7118d054603a830715e6039c18380ef029a034418483050ce619b40ae8aed117229840428ad104222ba40a884c3037d08460ae80e7060e19b43398305061205340688aed010a2b4453088b901de398c55d84c3033f1f6c66d415d81a20c1c583866d0ce60c1c184814d02ba021456b415d81de0c14183884d0e8a126407881c702f622720a7c925107d0216042872f0d9a053c12983c11d85053e320846d029d053618480d102ba067c0a68307132e01d40c089d6833f0c1c068815d160e067c03a80d101ce05740a683050422060454e4211838e1c045548211026206045d842118e8206045ea419f80ea03440ae814d0ce603a407981810e5e2e320a7cf6909590536336830700ea03440a78185029905763368526829f19147838904829b149c46040d182ba053c077814d01a2084426787a30b3e16840cf830715fd067e18380cf15f505760a784d501ce0344077814d02ba06040e38701155201d440382590262067a0aec0ef01a205340a78075046205746788906846303bc068814d038e12643c7814f074a133c1f486551d62096c488414f8422061410880ef01a20c1c0a78d3915822b5c18386b7065e340a0a7c0e7060e0844077814d01a219cc0a782d51581053e69c81c70e022aa43a5828d15a222d4098814e842301d41838af301de03440a681c70e022aa403a80e71206067c0988bae833f1d045e94191806a3ccc7a5418786963b0a0a6c307060a29a41828075033d041e35b8c4c81df)) (q (ReplayFast.packedGroup 6 0xf5a3a2c8251dbe3b640fd837f0d350d8e3a283628e970e7c1aac35503991d162e58b010cff05e4489436386c624240bc8af88b63153433f44a18c6e12821a7c3a50e8905862d8816084b30d3c12c46f188e21bc203ec667048201f411f4749848e3d720a7c24b029d0bce41282f283bb18cc0ee4745876e352a034c0691ee90bd641282f4854b3df4152472382021c6e32682e08b3703b444a451b899a135455c448580f231f213ec01b00f60134682427981b2035c28d421d82f2235a080c2db0201085603d8151848208fc13e82148203121406781508187030c13c80a502020872242c48508a10e0e3108351091e0e0a2c6cb9f15e628fc2f28a9a894b041425287fa8a37398428d875a8b0b06e44a145498cda08e228fc5cd15990ffe5ec8bd717be0cbe2ec81be845f06ec38d41f398e62782068c32f01a208bc2cc81bb025e0ffc0f9825a87ff03042c241f3865e166411780d1037604bc0f983ff0967133409b41f386e607ca1ffc32f0b3208bc0978e390f0a0b941ff813706b63caa1e8c21118990cbe0a882db01a10c560828076830713345134151990a05e464640d181a2060c117832f1766054407e89e113be270411684cd13ce17b42ec8df6830708bc0c180d10b19060e47a80d1865e08bc18a8599030613e41e8815101a20dbc6264315862a08bc48e8b950b362e3c63185c7026d0c56117831519da131218ac0c1045e147c47388991226242c2a48315072a23c218ac4b308c60c5228fc22f072a147c33b85cb172e1c845d2451f8c9a147c3df45a1898213345bf44c5819e250a197c22f03060cbc26285a10d6e33b47a087588b430cbc11784c506e60ffe1ff822e898b0cbc1178599098a168471a812e8b431a7c262c32f045e13142e38722898b1d1409b84c50b411d160608585181204dc079825a8b0b28842e68a4e865f23d4117832f189a1adc2dd80c10a3e1612393c90f0b36242a391c0c10e89060e39187270b321a34391822f0e4e1664097844f0306030471a87458e8a2e5c6eb8bce8e8b1d142e788748e8b318c4b085cf01e6131460489228e4f060c4a14723830611422c2c4b90b091b062608a288b87130451745a196be17345e7458593b629146048c4d01d205b228fc0c10b4112e65e384b917450cbe2e1851f0b962e5c2628bce8307060c360822f089e1ae411785c70b860cbc2c2859b0a3d1c461b9859c8de711c43b446c1830608bc6268e530b39167e5aa85cd1749060e0c1822f0b3e1ae61b784fd0e2a05b43ae847108e61f546824183819e08bc0c1822f072a033c71d85c38182193447a87bf0b4315842e58d15149d167e0678c4c8af3158c79f432f865e166c4e884c513790bae31782ea865f274c4df422f8c9a007c2cc832f045e022c2cf85c30c661b0476c8c931caa18742a7835b04ae03a42bc8b1b099a32d22cfc32f0c9a022c11780c1003e16642cf8a4b0d723b646498e550c3a153c1ad825709aa38e407485790f0a30145ca42eb8c6218cc515422f865e166417585a109ba1bcc0dc822f03f5145628a84b08de717d42d0c32f0b3e16845eb82eb0b321ae40dc81fb06f20e4a175c32f0b321b0437984dd05d62c6c0dc81fb06b6232c2e1828b099a1b92379c6c1065e03042cc85a10b3e2f5c4ef8a4b172a06e414584c903f60d6c48786e581e6351a360c5f50d73167c19786c08b87030450a4585972a1bcc5e644c38b9a266a197c32f019e130a2a0c5cd141d130e26184dc8a7314e449985cd126d14e62e785d5161d130e26a832f019e0cbc2d080c117b2130c1b1cafb148a213c428821706c62f7a197c9430b320cbc228854d1dc913ae1b6829b0af1130e0608a450c660b6c4ed81dd12150d0631384c2865f0cbc067834118c511de07e800286830d0426485f486830d040d1832f018238d468a8e49149d0d061a0832e86c70c440df847719610cbe2a084eb0a720d8c2288217018219341978a4510a2213c71c87831c7e0b6c57d81bf18be11de2ef84768adb16845ef44779c721e3c27481bf084e3a340ad827486c70d8c2b685850b86030423b8a468b8703042d08a1708ef18cc14587dc86c711dc58c836288ef18b4060853908ed0d761ae8b6689d713ac5ef45418a720d8a28fc51f178d14e62d084dc890f3024523436389aa0d8a23bc9db148a2e3c14587ce850f026c14343d380521c2c23b42c9859207da117c379045e0e4e5248be0837b11e435d415186e613e470540c1890e05440de837303e603041b98722837b03040a884870b320b4c17581bd1dbe3b821b8c98913ce15044ca42eb934a167c4ef41f383761b92060c0c1090e05441b883730b3a16647528943025e0f4c35c81a301d216ec68540c182a2121c060837903e608be2cf839281830dc40a884870182167c5a28b25169a176426085390f322cdc27f850909f22cb41f4822f0b8503061b88ea50182121c2cc8b4309aa0baa1b8c151090e0dc41b986b707ff16744a1437183e6167c1b88b4487270ffc5a2437182a2121c0e783fe83e703040a8848717c22d0c26a81f301822f9431684870b320bae48780ed1b6906c623981b083e70de452440c182a2121c2cc854d037a07cc76f80c082a30b4c24381510e220e4c4ef859f134a2784391837105d51c8e4f0859d0d491c764f086a58b9e247a1c9c5990a9a1a940f9c5ab0b32) (ReplayFast.packedGroup 6 0x174452140a3805601dc26680a315aa05e447240a3814601dc26984d5005602bc08d812f02f22322097c4f90d6e0b5410e85d102f2242208dc63301a219443c2870312022cd440286b713c22d7449e85d102ee2f12057c02b157e2bc435b84f915960b5469840a380ee13040158ae102f223ba015c02b00ee060c03b84d309aa00ac05185c3039e02bc27c82d50a8102be0e785cd1431028e03b84d5005602bc05186b701bf172c50d40af8b961b02015c0af005618cc03b80d1099a037c32887831c7e046c2e7812e8237133408d412f926a254433d85d9072a252a08dc4c10b9e252206fc077099a02bc015892a815f00ac03b84c109aa134c05780df09f2046c0e782d50a71046e03b802b0982173c4ab40df8276073c49e40af80ee135401580af00ee130464040af829a1adc49f402b815e04bc06f811b00ee133426a84c101a2064c0da81ab16fe00ac58d41ab82f22282015c1c1104a0c2414c802b0b6a09a413c8c928327070403b851b0b9a1654561412f80ee04bc06f84cd02f22502097c0df00ee133456940df823601dc26a80af0612034409781b503260704412874502ee0fc406f80f706da1a6c0f88239041629c20c9c07709aa1374097817900ee13040c986b71a35064e2e588ec825f01dc26a80af025e070414e817705c104be03b84d509ba173409786b71a5104be03b84c105e5046e03b80af02361f4c2e685ef025e06aa08dc07709a6135426080af0236064c0e0829d02ee17345864193832605e446341938cba2e7208dc07709a613542608add02362af20bbc1c106e6037a08dc6b71a5d02be03b80d1015e05dc2668359099a18cc32887830e1a1e14381828b12b2201408d873311d505de2668633131e06ec45a40af815e01dc26a84c10c66034432684f90ca21e1438181770326280416a81cf01d23a5c26141938e22122440288c482ef18cc06886510f0a1c0c0c98a0101d2172c74b89a30d7205da0c9c6330ca21e1438185cb05e902be03b84d3099a18cc06880af11c206ec4dd40af80ee134c31980d10ca21e143818193015e13f42e689ad100a234a0c9c4d3032613f469641bb85160fd20dac6330ca21e0c3868293061a047c16141ab89a613345c440af89a6135426081ab134202bc59141ab85aa1cd46dd89c68327134c31986510f0a1c0c0c9872f01d23a5c65c419389a613045ce411586d61b2a080c54d03f903860bc85c080ef01dc504807f82f2226203bc0770cfe01fa057cf6d1d2d01fe58080778c66034403f81010c9e1e0c3c78e3f09d201dc05785cf037e2942057c11300ef01dc070807f02020344319864f0f0a0b940578193022a324c72a861d06b6095c074848b0dcd045631285b5022a186c30a861d0a9e16c412b8ee9014a39b208ac1bb03da04540f94193815e01dc07080d10c6601fc327878505ca064c72a835b117e3cac56b419380ea06ec2da8ad7022a07b40f8861d0b620fe412b804501ae1afa08ac7a500ea0d6c24580e904ae07c41fc80491c2d02be070807f0f4a01dc03a80d10c66193c3c784e90f0638fc3c28f190376193414e80df0e8a0dfc1b68eb70d3612440f881f5015e064c1fc81b50d0e1b7c105853b09fe147c0fc8c5f156901fe070807700fe0344319864f0f0a1c0c0d580d10c66193c3c287030b9e1734107891e80ff01fc06886330c9e1e143818115045a3a5c12f411581a218cc070864f00fe01dc06787831c7e1e1438181150b9a083e74b80e90e7a03b446c407f81a218cc32787850e06265403f8e96837f317c0df832f1d1a17742ef815b10ae215413a41f397360cbc5ca41ab8b9e318c4b3891e822b07cc33d89e68227173c49740e18e3604041eb8c7e8187011c0064077818601dc0708a25145a144c44b40e180ee2e94061807701c204041758b9701a2193c3c187470629038603b89e10186038448e8a2481c3034403b86550f0a1c0c4f080c31cee3a5a051c5cb142101de03b80c3145e118c513407781c201dc71c87830e8e173c18a895680ef1c6c08981bb01c201dc71c878505ca028c72a82bb06b6187418140a3837607d40f881e30146041414a411387fe1c6a070c0c3045e034438d8b7f020a0ddc0f581f503e2078c63180a38552085c0da81ab0222044c08a8f3901c2008c051820e835737ec7008dfd1af2091c0d580b709da3d6a117c71b045e294c1f9812f8b6a06ec09744638a262262117c22f052a01da181ce6f04ad0a560bc88f0845f1c6c080822f0a26243c03b822f0a2638e43c1870d0bca1c6c181822f08c61c6c71c878505ca034460083ff051206ec14a80e90fd50c0e18188aa87ff01dc08083d78b960ffa117c71b018631d42da822e80ef282457180c31ca2034432787830e8e041403b8ad686ef381c79e8f4306c737d40918d9285eb272440288ec8343082c0d042f38b962b7a061c0c30e350b862e68ab6853b1cb434182e08187030c14e81bb104e250c39682e18dae30aa14ec4510187193406182e084b3293c0ee891281870d8c0dc872305d60344327864d104a1d1412c858f01be0db41bf82f30d3607c40da820b01860a7451f817b11310a763c187470e1a16340bd88b71cb6061445c40df86120ddc17a81ed0c3a037a12cc1b90e8a209431384f90c960f5c1b6837f0ad20bcc14e862b04b218840fa80ae87af0c241bb82f501ee)))) (q (q (ReplayFast.packedGroup 6 0x377c6ee8d711be237b41d5800e894b104403a81b9105607b42e380cf005607c4120807b037a1c2a208c0cf0b8e07b42a7839e83db171c0dc80cf001a18940f681f1008e02d603a8e90808f19d42088240801b185432f8667019e06e464985ed03da011c00680b503e20902023c1f1008d12860dc81508937221419f8c98891700647a9448981820cfa23eca55067e2912231c4d70a410f4e31283d28713232c244848b16960e241868b110ba2175459f81b912710e262458b4b08c62c6c23e8389018511f624580d11695118e23e8b3f105217d4148c29108c63daa245c48b02f2232a24cc5af1d85122e16f8ac0832715342d3863f0325122616989a489070b943818392862b005418a412f8932126c097447f83860a920d9c1c3036600a20e5c2470395075e3398cd681c317040bd80e115e5068633086bd03ae0682197c04f065d071602783730389110e36781be838b065416981c4874302cc7ac8e9108250be6195800c807b02fc76a8443042e0fdc01e416997e6049409482f8826705a409942b58c520ad2020c3a1073e026c0204415882a0e7a23dc4fd127d02be2ca80ae88cf30ac05742158e1615ac10a44638c36327471b402784a6009a22dc0ef0bda37da219c3ed086506c6184858f03623daa089c1131601113648689dd01e62e4a219c47b0d9613dc7678212882b094c35a44018d5a0e140e843ff8166105420b4387802a00841c38ef287f31564642423b89f63bc428b80a880d701ac11d40858e2a02140b6433f81a20cfc1f3c55908150cfe2e582d313c224a43c28703067d0e0e1b08382877718cc28c830c876707542ab439381e60acc2b28d1e871f1c3c381856113610e2e4e888fd100a28ea19fc913100a293a186c14b189901de27a8076861311c4200416182c20e2a12ec65f1d020034330825d067e3b6a16ac63d094905be05e816e84b3132406141818ba226ca0a5c4c5015d04de1dd894681730a7c2a28250815f04dc057814b061213541d985cd19f502be0a5813701720b4c0c08259015e17342cf84bd1689060627c82d507e9052e0c082d3071e034409b8625061a0fe45bc839312862dbc32686870caa1e0c71f878b07fa1e1478c870302960f9c27a86f487f3193434386550f0638fc4a1839300ea2fbc5bc83e796e217645af808116ad0c360c0838f0b9a17ca0c0c137030209661b98c1d0ed106060c08b7903020b4c05c813707ea0e4c5b8854b0bb2167c3518b108303096416980b9026e0e3c06886550f0a1e0c3a38f190e060fd4312869f0b9a2c04489859f025e2ab42508661053e0c345dd414b8302052c1fc83ff08660f9c09788d2886729ec53f867883032b2c46b818116b90fe61fc88d1025e26aa0a5c5cd02950ffe36c89ac87f329dc2e68a8e84b7119c788413789660b4c06881370d3e030c12d423586fe08d21f9c46d0e5e176c1f943f594021b8c23683f384a61aec07c438f85ae02e212cc5cd17d1030e079892d19c6193a05cc02b066a0b4c2ac864d1286085c6538511019e0a0436e8e3103ee16d406180fd04b2115c3eb822d1ae237c46ef8de51bba02e4018818d048e1bdc13d4259818600ac4a18ca70dba0a0406785111c6207dc2da830705a603443128269045a0e2452b864f0f0a1c0c17282591d2e0abc66f8a2684b3270441f89ce818700ac4a18ca70dba0a0406785111c6207dc2da82d30186096426a847e84b30fc452b825914a61734145838f11b10fc6443817b13a9030e14080cf060e18940e082691d9217b406143db89aa130459243d78ce609020b5c16b01510eee2ea897287672c442678b5e871313542668b1a84d31a1413443838992120a1bbc4c11751025e04b845a86bf0d440cc435d9cf2142a0a0c389028106660cc86d486b3248c2ea8a20865f01240a84329886e17a218ac09500b9042e085844c86130dcc644407190c21f1440a87d9106201c442342b5856a0e0a16ec0290652035c25642d385a60b7214ac2950a4a1eca13cc27906120614482430d8eaa1ba476184a90ee502ae73a814301550c2613c88c086070dbc79342dd85ba0b6c17ac02b04d709ac58342f3968e2c4c1ed8b2e82d304a408f8d768287050c0b48e7485d716845d342e1844625c2167c4cb173107f6119872f0c2230f20c1c1fd030635ca107c35f041d0a760538d0085332e6c6678b96852b2a7c57b830d14810a4e3d382cf062627bc52f42878dfa147213cc17b02f22bd213aca2116f20c4c54142698cbe10ca12fc61d09d607b212bc0a7050d031e063824084632ddc2e88bdc845f174c5ee421d949a1942107c35d171d06f601281bc83f307e425641fd824604746e841bf83fa06fc1dc83ad0766360a0fec1bf03fa0ebc1d38d8e83fb36241da8e2083f3029477441bf837e07e41d483ab1b2507e66c583b11c59060e08b8d7a82732a5409c82471c29038e5518bdf148a038c5d140e781ce2c740c141f389fa105a0e0c4f9141906fe7128e1d076e36120ddc04d070d032e21580ca836b141c2f38231167506ae21b8fb28327076c704418389a212fc5d04177831a1d24299414d8e16253c50e414b9a462b2209dc7770aa6282a097c7410296071a08dc5cd14f902be2cf84bd1621028e3c583fb077501de2378ebb188100ae03b802b0146130426a84cd09a628b45098a25147a1adc27c8a1f05aa) (q (ReplayFast.packedGroup 6 0x51c01186270c92031c08482d109fa0cec06d807504220b643434147818e04543138649019601d4108813b03aa042416884fd06760b6450086868277045406584fd018e0d043ff81ed14010456332846d072e0e640e68075022a007c18a88a903e2023a08ac2d31d8a197c08a8c4f08da01f43328d610c2a031c3248639035e0b7208ac46d00fa19946b0818b140101f603e86b70197003c626408585a60d1a03ec2d700fa280416c808509fa0c3413c408588da08cc03ec00f018e192403a846d0c4e20ac08a80850032006c022824102a201f46df855704aa0e6416882830bd5021600780c70c9211b43138147143a0534042819d076502160a68147022a01d4042813b02e2031c50e800f0aae11b4313858901b6032c0df83888197032c0fb4171822a031c0a38a1d029a15540cf414d818e051c32486270da5051e08a813b08da051a09dc0751056003c063846d140e0d2c21b8ec3070a008c331865f04ba3b1411c8263189e05c41ae402388da189c011813a822b04540268196828f19940e64115801e0b643ab8115032a13f413e4115821207b2007c711001a0b6403a846d037204541bf86e3001e1bec0c48045028d003e16c866b09fa003c77d411580ea06e441580c7001a28742a7846d022a06f40a6419785a6062e01180f8818f18740c58c97018d06561868230818f0a5c14f82a10546062c62680c701f230920c5c18b05420a8c0ca806700520da430c8235189906560c582a3052e065407c8a00832b0a841518195189a0a8414f80750941065623686b709fa1ffc05a418b85420a7c03a832e818f01d4236807b04ca012c0a84085950a031c02e4025816e091c73d81ca8047008c0848649072211e41ca84ad0546009404282d301fa189c1b98ee702e20b5c0c58198810b008c16980fd06de0dcc18682d90461008e04281e505ae02140118109054619247734023810a04241698023150a07ac16c8187019b03041354023810a03f400b801d004a192401182dd0876033400b8025037a16ac1c240cd8c92009400e801700460b740b8843706f23cdc0c582d900ea084411e81e90ef2033429b8686810b0b4c07e849107e6328c0ca81ef010a0bbc228419585460b4c07e862707e604243248479004a0b5c00e801700460b7421b81d505a205c40c58589194607dc24a8450830f3afc08f81868283065c0ca81411d0d0c7e35784370d9216b42b94187825235ea086c1870a621a540868eb8830f11b439c8187095907e612980fd073a3b0c23681f8821b005c00d8e4302190c3e74881be85db110c1c442298b760ddc2d0830f04be068c068864d12521e1438183db045203a415982ec861f0c3c2608ba2861f172c2608ba485db0b4c0c642b7838e2a6a148c2d313a90a36169840f01da1c9c48a40858dba011407e808515090a1602580dc84ff030432840dd81ba079a12fc58f0295070631381c0815f328c05741b18d0606c20c6c06d13c9028e25b80a28273063409c41c3856e097a0d9c4e10bfe1b1a0d0cf7f0e5d063e01883dd039506060d180e91946119a007c1b9001e052a0bfc0c1125105f612c8b8a82e7103c07880c1173105761fb830c828f329c343414585ae0cfa09fc37309f208a402580dc827b0c8c2f5802a822b189421140b58612181204ccc9908ed01b605a89c100da273c4f3862d1976221a036c8f500d206040a54069816a270426680d113c213dc47a83f70c4a02d44e087e50fce1fa4036888700d20b9c4ea89e713fa1e0c2e78e3f123e05f44bf813f1396026409e815c813329e4180862509ee0b9c04c8115031e1d9c054828509fe01e474e8241061611fa09fc9fd0f1a125c3c18e3f028a141461c8493062e0c646ae853502fd045618082090642051a04cc4f70c4a28cc173813f02e60264053820904fe15240d9836b022a10cc1c6845c82e704fc0be83010c4a13dc173865f02e6063c15281b3067a1bac11c418f89ee0dac08a83ed0866139c22486db1c9d05f631284f705ce197c14f89650ede0c7c09f813d041605cc15283d306d610ca0b9c1c300f6329a034c8f500da278427b86250c9a1fa401586a50dea1a1c4f38069027a0c9c54c4069860a0a7c0b982e90416082473c811500d20df40c74173853e03444f084f70cbe189418583250f02332c73c84ff0a9a1dd408a8d27193e0a340d981a080db0fc44f080b51312034432a8785110e1a941728f1909ee23d432f84d70c4a27043f287e70a5628344ca89e706e21f2418785dd0bbe16fc0be817305da01b428641818372246a05ac291123606044ed8291016906060c0829191ea278435287e9052111560228cf6882303f4632440f97662792140c4ff095908560988f6283f710ac49040dd81fa03e406e81cc83db0b4c07c41d998de31b433a40b58372052a023c0c11825003e00780470372171c06780b503f5011e312800d0372003c0fd804708aa0382023c3070502011a007c0cf03da15a42a785c7001e13ec777400f819e07b42b4854f0b8e003c3398eee801f003c2d985c7019e0b4c006821101fa32643eb845a801f07b42a885c70372033c20880751056003c10a81d9037a00aa0ecc551050214447638344801f06e42088075001a084422a86250cea07b42b485510b66171c06782d3042e15642528c490a22103c10481f505ae076407e87d7045a) (ReplayFast.packedGroup 6 0xe41e28d588073013403383c5007219bc33886691ee607647c2812080cf307c1e2804d807201940cf866f0c4a19a4311806b0b7215ec0268c0717f601c4607842b0b0e162c6118bff172201cc0bb86e117da0c6c03380c50812116460883f7011a300c131832d0a7901c65fd8c19033e301c33786250ce2189c1c0840d07ee0e1c1208bed00e200d422584530d62267476080a91722099c5ff404d80ca0e2404a8cc5075e32f40e5804d033902561c480390c4a188c03585b90af6161c2c58095085601440cf8d111ab6338405b824b027205dc3708ec1188e0c6c06284090f7a116469e8d3507ee02342128cf90202054c3bc406b983e01ac6ac409d83c6307a01cc0650c4a189c0ca83c5071200e45fd8cc5075e32f41a581bb033900e60ca83c500720e2404ac6230c4e13541674039833e00e40ca83c50b0e162c2bd8c191a2234946ad8ce100a202dc1248a9502ee1b847608ee3188e0c6c06284090f7a07ec69e8d3507ee0d2421283e3021e04040a884d71aaa054c64584ab1f5d01ce0cf867108ba115c24280c500e234446708177188d01c61c4862702b224ea035c66f0ce219a41c481bd0396013402bcf7303b100e602b80650072307c6ac8e53037a17b40cf8c1f1a2e33246958d5f1ac602dc018824902ca109c09f4061833e07da02bc065033e19bc312860b0ce2188c3138609085a018404a809d013e3bc40358dc100ae03ec186807080c3067c01c8d17183e019466480b71ca600cc03986a90d2e01840fb4073836a0162030c19f1a2e34ac19b82490c1619c46288073016233fc10b8c4b04c209b4062806104a100e63128623078a16e2019c033181e00e45fd406583ca03fc06b86270c52019407e8c6880cb189431186270c52019207fc0d70c4a188c31386290252065c0328bf081af07b433786710cd2189c1e28c1f1ab207bc0ec80ff01ae04860908c9083df07b41e28c1f024e35620f6c1eb071207b40da8c1e83db07b41c481bf876206fa0f6c1eb0712303c0de8d3483cb013c0e5c6250c4e0efc30041bf875a30620dac1b5037b0ee41d78d36836b34d41d88d58806700cc0188cbc835f0ec41d48c14833f07c431286230c4e18a40f7819501fa01945f8812918d1065633786710cd2189c3148c1f024606520cecf7318a506660d38bdc832f189c31480fc832b03f40ec418b9a9e307c1c48523075634da0c0c42903023032058c0b1044609ca0c4c33f178d05f64ea817d11f901b6169806d045a339a0bfc1e903ea0aea069c56701a5018e1698063123505c64a685d3171d0566264815881f713ec1c3844f01f505be169806c82d70cfc326806d08fa077448540df81a20c340d1842901be290a0b3c5cf122504de10e805f818224a402f8e9f04fd017e02f800f018224a44b98137018224a43c9413780be073c02f800f018224a409b80c112521c620acc4cf1715017e13f862f018224a45f280c10caa24a45cd84c9072a2d3201ec05f0079054602f83428017017c005414f80be14320a6c05f02cd052e02f816e828f017c0a7414580be05620a0c05f1de904fe02f8f208277017c2ad411580be1112087c05f0a59042602f82008203017c79d401380be004a077c05f1da9039e7d980a5021d036e0798236819b06e405740cb81e231aa047c08f043e088c677408f9966086c65b40778cd219c41a2868e80d30b4c11640659932030424d40639a2a0d62030c42d02d5008e2658388800f07ac0f482b904a61b0c003802301fa1a342b8875700c21534344807d1285018615f854d03d2110c0cf80e7036a14847178e2701a20bca011c2b9004603f2025c30f0711008e0dc83791285001e15c80fd027e07a40f5806300960de4011800700c1012e15c80fd09f20a12011c1eb00460ae407e84f90096306c06682f48097012c15c80f901fa094c09f81e903d60de403180d900ca0c3c7a380771f5d019615c80fd027e0e22031c2b901fa094c09f81e903d6001c17b81010d3a0ae407e81eb04a607a4003804b0a9a122c06585f906660ae420180fc800f076c0034023857203f409f802309f2122c065804b1c6e0bdc129806302021dd417a86af1835018e15c80fd027e008c27c868d082a018615c80fd09f2189c1fa82f5141a250a003c60d0c2a023c21c80d10b2e03bc003405f80be172c42e405f90ba036c02f8335005601843b687870275018608480db00be0cd4015806310ae191c030806510a221ac2a6817f0f0a3c643a681150cc20a7c3ba80691086138c2728837020220f2034c0db08ea18ac41e87c1106e0b4c390806880c7019403185c910d5017e06d805f028224a4435414181a2036a09dc17f10d5017e410805f01b60514428405f85a61e1438184f105ae036c030805f0fce1fe44d88e97034603a40a58c2b0f821bbc41b40db81b620840bc87c0822b018403188110e862082084c5cd1059036e16f88668197005412140c7856e2752042c66105f101f603e86b70b3a313203ec6b706e6313203ac1410051003e2368649018e003c03e801d00ea013c0428615032e18e2042c01d018e003c03e80750c9211b4313839506bd01d636687390cca28741ca8084803b007403e800f05b2031c324846d0c4e0b5c03a8a1d06ae066203ac2d307ea07ac01180c104f1008e0f4808e803b01f40db81d5018e0454065813b003a))) (q (q (ReplayFast.packedGroup 6 0x7e01783890cde1894311862701161d5469b8413041d000e00281e9003e000c31186270c52326200fc01f000600143128623006200cc6628d59078600dc69a403383ea0012018c00503ea188c0018625006200cc01a819718a600de2b18bdc806b001433786710cd2189c0ec8c45023e3242019c0050c4e3184622811f190500c600283c3003f000c002819f0ce2188c313862903d22a141208c99032e026462982e118b5000e31385d70c5200c427f8003003e326c1a9401f806600c4002819f003e030402d86b300ed00ce001803109fe175c31283891ee600cc3cc856c8067000c7b9800503ea3562001c033000a067c54281e902ba065c62d800318a6078462a8247032100ce0cb8c690c4a189c0198e3309120e5433b4033832e001433786710cd200da018c00500620f1c0cb80310066189c31480350072011c6a48c67049a2e2a023c627090214ba01cc19718d2001433786250ce219a431387d1091200de1e481d8806b00d401b8f7318c100de1e18004806b00143128d491a6a319c1e68d5901820622018c0330c4e0014312838902b200c401a8f711a6900d631381590c4a18a46a48c6707522e2c1b0817c806300c400240338cde19a429e4031819210ba017c0050c4a189c7b840058c4618a40c6819f006600dc7918035007200c431286710cd201341238047066a0b5c1a2827b08fa0c2c37c828b0d4e3b042c88059000a00bc29982b10c761c04386811d0585011e01c8033006200d401b804d0c4618a40c686270d1e0af40c78061008e2c1c56b805f01e2331a023c6230c52063412380510c4e052c19b8065008e24745cd40658c4619bc33481850a862f42030c623198204740f58c871a9e0b2c0608d21066e2c1a026c19f1e463374030804d00b21aa434b857519aa1a3c165811d18f101861c4819f0ce219a419a82d7068a12bc02680590d521aac34b83e104f607fc2bb809119d6339422386b30d1614ac1ca8644809b00bc313862901fa315201bc037032e2fc201bcf73183100d601c8031033e189431183a5006a2ffc01b8c0f009a07dc5fd85b90af605dc3de8bec809b0e943128627006a00dc607834b1aa500de0198035182a0e9c60c4035806600d401b8bc91a9100de01a83a50c4a189c1c080330062337401c866f06961ef46a98f45188633042bd8176806b0e9401c80310c4a189c1d583b7006a33a466c83810f7a02b401b83f7186632bc0268cea806b00d40f5834e806b00e41da83a50062067c312862303ee16e4662857b076a0eac1d28b910dc21a6469a86250c4e0e041fb80350f7a311a01cc19f180e067c0cb8c5b024e3442018c0390066189431186290062078c6a7840f01a201940cc819f006600e431286230062078c6a781db0ce2189c314806b047238c40b984108063067c01c860b0ce218a40ed81e30062085c0308e3104da0b24166825100ce345c6648223189611540c140678c4a188c313862901a205cc31286230c4e18a45ee8e8501fa314a030c21703c61894311806101a21e22030c19f1a2e332410c8cfe8063078c0ed819f00c200e431286230c4e18a40338e3105920b3401880d102e601c421a8c5280e31894311856117b900c60cf80331e46014468b8cc91a563244018824902c604ec6b185f10316350c1d2841d027d019e0f181db033e00cc0308f23007219c411c806b1a2e332467f8067074a062c3aa8d630406350a033c1e3033e00e433881db047201ac033806080d7188c068897080cf067c68b8cc900e217b46b1406183b600e40f18c1f01a2188c312819f180e00cc60a8bdd10ca18a420780bf0ce22fec0338e85034e090411c834d1c62304416482cd083a302c5fa824902c603ba01cc061007200cc035858b0b26353c6b1807303b63322039c24b0c4a189c03883a5075634dc1c087bd07ee064462540718062092c1128b6c80d700e404e40618072067c2c58d168073076c0cf8039180e00cc68683b70af632dc13b86a903aa0f640384039807215ec01981d500c20e94035824b03b601c40cf8f2307de1aac2c88593199901ae2bd8039006601840ea83a5033e3c8c311806b00e3169419f85a280d713bc37c827b066a0bd2032c1db198101863128627071206bc1db8d330c02164c1c087bd009e35441fb8c43009a330201cc0330c4a189c01c8389035e303c1c087bd0c02164c1fb8bed009e308c5fd804d8496064201ccc19006619bc33486230c4e0e542a182068067019401c806b0066019c3128623009900ce01c806b00ca067c3128623006632dc6838563009b03445ee403380721664032819f03ee01841d2806500d600cc05b803900b21aa41ec804d0af60e942d285a303aa0cfa026c061074a019403580330072189431180d1009a092c1178b6c809b00e40688623009a018400f80650c4e182403882611c620a1c08582ea80e3188c3128bdd033e19c431482391d0a1a4c666404d80c20e94032806b006602dc01c80590d520f6434b8cc51a6a158c02680710c4a188c5ee820d018238c467c4071874a15ec2d1406b877e018601c859900ca067c1c481f700d606fc038840d00c101c660783b91a6901ae01c859900ca067c0fb842b08b20314030c19f0ce2090431180d1033601844b8406797f6158c6074061833e023c61d8c2f043230da026c0390b3201940304039809a) (ReplayFast.packedGroup 6 0x17c0e0802900be0b5c00f807d05a6004c14784b90ca61e14381803d071500a616b802c800f0b5c02f801f00ce00a402f80af0c9a001c39d402980ce00a402f801f045202bc0d1802b00c5019e014802d80be00ac49f402985ae017c016802b05a60c340d1802880bf019c03680cd00be01a41c484d505a603f406785ed053237da036c16f123a004c5c7406794a2034449487850e06318c0b7806703460acc079806c80cf0344631806702de02bc1c4825900db059c43a406782e2017e266806c805b0334016405b80261df201ec01302f6242a015c031003d00a6068801313b200ac4c1811b1541004e00985591899004e009816f067e017c3c282e50e0615642e5808b1919004e009896b067e016c01483690102003c01e839e805325ac009833f00be0a7c3c784e904de00a4115876f00ce0ba2014c96b00260cfc3e680c100be1e140b7805b06b61d7c0d1837b06d20c1411f820b005201c418284fd047e082c3e6849c80e309bc4b58013067e017c3c784e901b2259454c806786160ce41fc405b89fa25ac009833f00b613f44b58013060a0cfc3e6816f00be1e1403381a317f203a437883e918623414239807b00e9019e4b58013060a0cfc3e68241047201ec1058e371e25016e02d829f060a1f34326807100f601e411582fd0286019c07284131862021c055407183e6344c20c4067853e1dbc6b281431cf21a1a009c0670b9605bc19f805f0f0a25ac009800f09062e5a009c5cb174a004c033c5591919004e19f805f0f0a0b940408389195a05bc38185cb172e004c0748066802705bc2e5833f00be1e14381801300cf071c5564013867e03040b783e700be1e1403883e906b61d7c2af81a50352172c04083890e0603ac31887831c7e1e3c4b582ab05fe11a4556812f07f20c1c0338bcf10b61bb40ba86790146004c05e814c80e305bc19f805f0f0a1c0c3c1802f0862264c046855f00e10236046833f12d6003c2d4408d867e017c3c2802f05ca02041c4838309b5022e1c98b9681030204018833f00be1e140b78bf90e060abc2fe85ff0bf6172c2b2841b172d021e36582a507d604f2040c03102de0aa41164077842600ba039cc41005d01c6318825a80d71214186403d85b2172c2ac8ca1007a01ac5cb403d85a606342e5803d01da244a01ec3050ab232842e5800f174a0a7c02f840b02be00bc237863105a60634114866107a2342c0d1823905ae00f424282090d0e0c9c11d406b8b96244c02f87850ab2120c16988f480b313ec02c400380061572033c00304d10196001858880c3000c198405b80061bd202cc0031419015e001835080a3000c310404d826a2a6a022c5b70d1100c6169836f09fa00c400b80dc80630b4c0b684fd06de03e402283031a26105a016c1b90059007e01881b1003d00e61ff842b1c9d00c60168585003d00b600f825f003e0344651802d026e1e2c1fe8299149a2e5c5ca854b0b0100b600f8ca301a20e2426482d3149a193c3c583fd0c9a06340618913121e348c48b401f867e00b400f8a44805b0e240268031005a135419f805b0f0a032c0b8402d87121354026802d067e0142016c003005a13e402b802f067e00c40268ea30f0a1e0c3818f190e8e016460489b101d2280417386d112aa00e454640598e060cfc00184f905ce166c687402d8c9a11f41c4833f009a00c402b802f1666016402d878d092e1e0c3868e3f0f0a1d34319828b058a01840328bdf0a061dac01640658e0626c478c8bcb12ba00e454d406187120cfc0268057005e2ccc02c8bc705c60a2c319833f00b61e0c38682c50f1a125c71f87850e9a2f7c016c5031df2020422f843f06320c5c29a8441028a04240168eeb010e1c5c26f85bd08d60f9202cc33f00b61e143818487038e3024017833f147627d47258503060217fc144871e80af0b6c19f805900ad016e75187c680b31a1428a8059067e038a02cc00309ea0b9a018c33f00620b6c02bcb3302d5014652381dd121900c63428307009a0cfc16d80d100a2291c1458633085225640d180e9089a00c41864051800603443428307009a0cfc16d805100ae00cc7238269005e01644948c0d0f0a1c0c78c821501d22cf4069405980060134028830700ae09a401784fb141a31743428033067e03444fa8131012607d46554057867e037a028c0d1067e2254484828b12521e143c18e3f0776000c78c862d0d0a0c1c0198269114e00bc4be86ff06263d7c2e284d8809b0cfc16d89da808f13441c4403d83aa191c05c403984423d7a01bc361071100be47b8179005d00d605d80ee805f00bc5754033800614a2017c2d7005d00c67238b3c805f0b7c0178bc1067e2ed2017c2df178200bc51b88f701a20a2c0c080db170900be16989ce80570c743928b68803f0af401540058176056c07740038c4e18a407e8005003e00c41d2802f000619bc33886691ee631c463081e903c207d46298c550af20762018c0050786007e00180050c4a181c3018623006600d4002801f0f5a00bc33786710cd2015a00fc003000a181c30180330062007a017c033005e000c00286250c0e180c31186271ab2311463481e10b2e0a32017c003000a189430386030c4600bc0198d59006b022c018c1e10b2d00be0018d5b033e34441d28c8b00a6092c002815707860f1c69a8d490842051c202803d188d)) (q (ReplayFast.packedGroup 6 0x140fe803f083e0372004c03d000a00240058007005e005c335866301260244046800702d2061c20f81cd00c2007c00d80bb0091002e004802f000e005c169866d0cd6024c048830900160dec7d980210d5e0ffc058818702d204cc22a8e19015e02b402385011b2201ac715400b8cd602440144009800e19ac048800e800b024c00380a917fa3b7c0594001800200bc03740018002176416989e080030024000805500160012000c00105160024745838f0181002e2e98001800200262ec8058800317642bd80010056002c74b800901d201f44b3824501560a62005c28b0e021c14386800b1d1500265d28967000e0a62000c001051618d401a857f00121ccc00587050a7e00ec582849f02f2259c476800711c500ee000803500161c146e9400b8c6a178c2f0800100aa15fc0e480090e6615f4188828b0e561e7419c8c5f02b609c400587310baa089411382ad0e0e1c041fd82ff093e035408b811d030a047c08a814f00e21194235807500760502004c311001100d6188828b1d160026387850f0e061cac6a240018bb2016414585e30c6a0c4400280530002002404482c50bee143c0d6872b09da3d6c19c40058bb2030c5d2808706220a2c2f085e30c6a001474587330afe040c06284ff006a1ca43bd8461095900d601a833881870a2c2ec85e10bc618d406140c5806a2c12061c31110b600143fd403582ae00d2002c6a10a1e1e84395867d000a0ce2060c54705160c4431a82c10e260ff42c140bf805e00b43bf40bd87aa2e7a04ec305013900de01b8e6680cf024429e405b806e1b9403340438086077c02d40bb8a0214245e940b9810a0252030c011039a10dc30f84a700c102de21b80b58022001c1d1869106a9003618f800c8167064c00640198032044a058c019053902be00c8294815b006414940ab87be0032054c1610019029e00c8c84814700643c840a19e6a003204fce450019027600c875a8137336c006409985f6003204ac24f0019024e32d800c81231a04006408f8cb20032046c6570019022e321800c810f190400640858c7e003203bc01915c501a600c8ad680cf006445f405f80320caa02ec01915f5016e00c899880b30064580405780322bfa028c0191411013e00c8af2809308145d440458032095a01cc03911cd010e00c82f112ed009e052809b014e10b40134021800e06ac010403d8022001c748874a807300640bc8ad6805f0b64006402d8b6e0032015c5b30019009e79780128037006c03580691b0d006e6c680671c3d006616f800c802f004479e8e5d04650046006866b09fa13e4008824f0c22009c00c8017127d0066006866b0022093c308802709fa001c00c802d02c224fa00cc00d0cd60044127861109fa183c0bf8027127d004600685b7001a16cc00840158b5e0032008c47b0022006423880070035004627e848d02aa14c434a80150021009e00a8019001a124400380270b6e16cc0fa802b02d1009e27e800d0cd6093c3078407189900660068007039a3c4c33582d3004e006400d824f0c7e017436e81d6803700342db85af073d006600681e903d6093c31f805c802f00340b08456802b0034003801b0bb619ac00a82fb06ea074401f8044802b00342ed866b0036001c00a81d1007e1a741cf85af005900562ed84f90032005400b805f08ae176c027804907ae010c335800703e200b6006824f0c7e012a015c00d09fa19941c2853102220b4c32182c700ad00860598012803b18dc33e84ff0a1201ca009c01f005d003600e801300b600ac0068059004100a60598413001f00e422b4007801e001c009400f839e003a010c02d02f600f2007c01d000f001c397866b034239ac2d78020800f003c014800700a2107a003c02905a6190400386cd03f219ac29340518612014416f80e080a3190401486811e4a12642584029801e041a010cbf70e72003c32080070219003e007802900421cbc0d087390ce61b141bf836d0ade028475b40218052003c0e781610c820b7c003846d01ee03d403b86bf00a20a6c0e180210e6d00a600781610c82001c0fc85b30341003e0e781610c8231642d3854d072e198c0d08a670ae20aec15a824306cd001e16c8007039e00a2003c00f000d015e02b802680530b640078028810303647a740779a3a0212017c02f00ed01f625d8505062206ca03dc0e900f3007c017823280eb0e941b24071877a0e22036c3ab071101ae1db838880d30ea41c4406787620e22032c4b7071100be27a802e80c713cc017405f89fa02d202ec68905d9013602689d4800f001c4a2405b800e09aa01ec007122900b60038bd08057001c4b64029800e1e2200ec0071df5004e650800780be004c0d880071285004e2288007800e04641864007800e017c0188389005613540db80c105a607ac0f48ebf1e920d8a003c05f09fa00740148013000e150c02d401d80be0c240158031003a1a72014c05f005600b43dc802906f60da44a7866301820b4c01e805d091e3d2403181f1030d018e0ea806503ed017602f802b00620074014837b06d200f4009840108e6039c0b4403d80be00a41bd866d00d600c402e402d80be13f4018802b003a0e82014c05f005600c400e84fd0166104c184869c803f11bc01740138362017a003c05f000e0b5c00f4007800e017c01880cd1285001e01480070cc2) (ReplayFast.packedGroup 5 0x5a600140008003094500160008005002a015a001c015000900060028003000e00bc00481f503e2078c0f5800d0002291451380f10ba603f46f28ddd1ae200946ef400180060034016800700120a2c000806900b60172000c28b00022f7c01b800a800300040e9400d805a008c005c0030071002647a8007805600161698003045a001401782d312fe000c169800513820024169802f000a001c005800d096a1fac39f870d0e8e0b52006c00901420b4c00289ca8017024402180330d3d002600282d307e1001e169871d000b001c002802f00a1001e002802f00fd00160018007000a01a41458d4706b6006404d80a6800f000c0028069096a131c03b80a1009d001674b87010e1a00140968005000e12d42638bd301422ea2003c003000d00160018005000f001c0c28b8b01422dfa003c0031d2e1c0438681050e6605e447540059d2e1c2421e883f18ae001c002809100c6020c5d440079d2e1c0471f8709087a355c230870d0142001c0c28bd2800f021c3998c5f02060a02002c1850179000e0028009017200340058003000e0102001c03d0026003c0048007002208cc00b85e9014a02040048005012a022c05880a50c26003c00881cd000602740a48045038a02fa00bc017000a002404a8613011600c40548003012e02742284017801e004411980310026036404b8f4e8027001c00b8f410025005e0048007016a009c0258009000e0ca2007c009000a027a004c02d002a00f2001c02f000600240028099016d0026001800900be001c00b800f054e006c099400f800600c4007401b802200141e783cb1d2a0252001c005006a001c004852b00be000c00e802108c6006c153401d800600840fa8009000e02b403285010a56118c00e8df30246364200ec009000e02b40328f3d03ea381408e8d908007023c00880090a56017c00381cd0c2e187c00f81f508c6007405680650a023644711806d000638aa00ec003054d002600480af001b13e400680288013007400484f9001900760148009800e2e7c004801d078a004400280950c220efc0e6401d801200740028035812a021401e401d800e023c008801b039a185c30f80028037001c7a6400d80ce00140038f4d0de60032004c029052200a402f82a9003600d40048bd30a12007470d879b0e0604940634009802200a400280070256002407486b503ce08cc04f8763078202941cd4035805201cc03c812b01d20022014c0050805006e003846309fe0aa45e986370cfa1e6c381807b018d003e05482750ba2028a002c005001700c40548c4c80130a9c026400580122a140f0800705a619ac049803d07fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27063 : (runProg 6 (evenMask 217) (s27063,get4 s27063 0) p27063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1044,Z5435,Z1044,Z1044⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7244 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z296,(R Z4944 u78 78),Z296,Z296⟩,⟨(R u84 Z1219 84),(R Z5538 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2151,Z6200,Z2151,Z2151⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5038 u78 78) u117 117),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u126 Z1530 126),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z6488,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R u16 Z774 16),(R Z5326 u127 127),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1759,Z5759,Z1759,Z1759⟩,⟨(R Z2634 u35 35),(R Z6852 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4459 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u54 Z1083 54),(R (R Z5461 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1987 7),Z6024,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z7810,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4969 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5573 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u35 35),Z6264,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3339⟩,⟨⟨(R u12 Z555 12),(R Z5218 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1581,Z5672,Z1581,Z1581⟩,⟨(R Z2448 u127 127),Z6582,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3609⟩,⟨⟨Z859,Z5356,Z859,Z859⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5800,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2680,Z6892,Z2680,Z2680⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4636 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u118 118),(R Z5493 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2048,Z6080,Z2048,Z2048⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z361 71),(R Z4989 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z5595 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2252 12),Z6382,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3425⟩,⟨⟨(R Z646 u78 78),(R Z5264 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u92 Z1639 92),Z5696,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6664,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3708⟩,⟨⟨Z908,(R (R Z5379 u56 56) u120 120),Z908,Z908⟩,⟨(R u99 Z1847 99),(R (R Z5835 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u54 Z2726 54),Z6973,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z5513,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z427 65),(R Z5014 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5621 u117 117),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6434 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R (R Z5295 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5736,Z1726,Z1726⟩,⟨(R u54 Z2573 54),Z6708,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3780⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1888,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1888,Z1888⟩,⟨Z2842,Z7109,Z2842,Z2842⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4392,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1051,(R (R Z5440 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1954,Z5988,Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z7308,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4950 u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1235,Z5545,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6216,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3318⟩,⟨⟨Z535,(R (R Z5043 u78 78) u117 117),Z535,Z535⟩,⟨(R u126 Z1544 126),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z6504,Z2413,Z2413⟩,Z3569⟩,⟨⟨(R u16 Z782 16),(R (R Z5337 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1763,(R Z5770 u117 117),Z1763,Z1763⟩,⟨(R u99 Z2647 99),Z6861,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3861⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4504 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1103,Z5475,Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6032,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7841,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4975 u78 78) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1288,(R (R Z5578 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u99 Z2232 99),Z6284,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3357⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z5231 u117 117),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1600,(R Z5679 u127 127),Z1600,Z1600⟩,⟨(R Z2453 u127 127),Z6592,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3615⟩,⟨⟨Z884,(R Z5362 u127 127),Z884,Z884⟩,⟨Z1830,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1830,Z1830⟩,⟨Z2695,(R Z6897 u108 108),Z2695,Z2695⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4648 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5499 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,Z6092,Z2057,Z2057⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4998 u78 78) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1372 92),Z5603,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2256,Z6394,Z2256,Z2256⟩,Z3443⟩,⟨⟨Z651,Z5268,Z651,Z651⟩,⟨(R u1 Z1666 1),(R (R Z5704 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6674 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨Z932,Z5384,Z932,Z932⟩,⟨(R u99 Z1854 99),Z5841,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2745 u61 61),Z7041,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4724 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5518 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R Z6154 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3200 126)⟩,⟨⟨Z440,(R Z5019 u78 78),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),Z5626,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,Z6442,Z2342,Z2342⟩,Z3506⟩,⟨⟨(R u71 Z745 71),(R (R Z5304 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,(R Z5742 u127 127),Z1743,Z1743⟩,⟨Z2589,(R Z6727 u108 108),Z2589,Z2589⟩,Z3799⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z5418,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1897,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1897,Z1897⟩,⟨(R Z2849 u56 56),(R Z7141 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z4304 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4411 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u117 117),Z5448,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R Z7535 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4956 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R Z5558 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,Z6226,Z2180,Z2180⟩,Z3322⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5050 u78 78) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1560,(R (R Z5660 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2426,(R Z6518 u108 108),Z2426,Z2426⟩,Z3575⟩,⟨⟨(R u1 Z821 1),Z5345,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1796 99),Z5777,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2656 99),(R Z6878 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R Z5480 u127 127),Z1110,Z1110⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6048,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R Z4979 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5583 u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2244,Z6352,Z2244,Z2244⟩,Z3375⟩,⟨⟨Z609,Z5245,Z609,Z609⟩,⟨(R Z1604 u127 127),(R Z5686 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u16 Z2463 16),Z6608,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3635⟩,⟨⟨(R u84 Z894 84),(R Z5369 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,Z5821,Z1834,Z1834⟩,⟨Z2706,Z6901,Z2706,Z2706⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4683 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5504 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,Z6108,Z2069,Z2069⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5003 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5609,Z1393,Z1393⟩,⟨(R u12 Z2260 12),Z6404,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3456⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5276 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5714 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6686,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z943,Z5397,Z943,Z943⟩,⟨(R Z1870 u108 108),(R (R Z5850 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7051,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4224⟩⟩,⟨⟨⟨Z267,(R Z4923 u78 78),Z267,Z267⟩,⟨Z1196,(R (R Z5529 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6166,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1475,(R Z5634 u117 117),Z1475,Z1475⟩,⟨Z2347,Z6452,Z2347,Z2347⟩,Z3522⟩,⟨⟨(R u71 Z751 71),(R (R Z5310 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1750,Z1750⟩,⟨(R Z2607 u118 118),(R Z6744 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3823⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),Z5423,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R Z1920 u117 117),Z5958,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7163 u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5457,Z1077,Z1077⟩,⟨(R Z1976 u118 118),(R Z6014 u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2960 121),Z7788,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1268 121),(R Z5565 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,Z6244,Z2187,Z2187⟩,Z3328⟩,⟨⟨(R u12 Z548 12),(R (R Z5056 u78 78) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1572,(R Z5668 u117 117),Z1572,Z1572⟩,⟨Z2432,Z6528,Z2432,Z2432⟩,Z3591⟩,⟨⟨(R u65 Z847 65),(R Z5351 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1808 99),(R (R Z5786 u56 56) u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2666,Z6887,Z2666,Z2666⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),(R Z5487 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6056,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z341 7),(R Z4983 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1328 92),Z5588,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2248,Z6360,Z2248,Z2248⟩,Z3385⟩,⟨⟨Z623,(R (R Z5255 u56 56) u120 120),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z6628,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3670⟩,⟨⟨(R u84 Z903 84),Z5374,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1838,(R (R Z5829 u56 56) u120 120),Z1838,Z1838⟩,⟨(R Z2713 u120 120),Z6921,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4700 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),Z5509,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),Z6124,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u92 Z3106 92)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5615,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2308,Z6418,Z2308,Z2308⟩,Z3489⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5288 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1704 65),(R Z5731 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6694 u108 108),Z2560,Z2560⟩,Z3760⟩,⟨⟨(R Z969 u67 67),(R Z5404 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1876,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1876,Z1876⟩,⟨Z2836,Z7059,Z2836,Z2836⟩,Z4248⟩⟩,⟨⟨⟨Z289,(R Z4938 u78 78),Z289,Z289⟩,⟨(R Z1206 u56 56),Z5534,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2125 121),Z6182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5034 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1496,(R Z5639 u117 117),Z1496,Z1496⟩,⟨(R u126 Z2386 126),(R Z6478 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3547⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z5317,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1755,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1755,Z1755⟩,⟨(R Z2612 u118 118),(R Z6760 u108 108),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3833⟩,⟨⟨Z1023,(R (R Z5428 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1925,Z5968,Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7184 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4359 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4380,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z5436,Z1046,Z1046⟩,⟨(R u54 Z1934 54),Z5982,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2949 121),(R Z7261 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4945 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1220 84),(R (R Z5539 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6202,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨Z493,(R (R (R Z5039 u56 56) u78 78) u120 120),Z493,Z493⟩,⟨(R u126 Z1533 126),(R Z5648 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2404,Z6492,Z2404,Z2404⟩,Z3564⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z5327,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1760,Z5761,Z1760,Z1760⟩,⟨(R Z2637 u35 35),Z6858,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5465,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6026,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7812 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4971 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R Z5574 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,Z3341⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z5219 u56 56) u120 120),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1582,Z5673,Z1582,Z1582⟩,⟨(R Z2450 u127 127),Z6584,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3610⟩,⟨⟨Z864,Z5357,Z864,Z864⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5804 u56 56) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6893,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4639 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5495 u117 117),Z1129,Z1129⟩,⟨(R Z2053 u56 56),Z6082,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4990 u78 78) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5598,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,Z6384,Z2253,Z2253⟩,Z3427⟩,⟨⟨(R Z647 u78 78),(R (R Z5265 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1641,(R (R Z5699 u56 56) u120 120),Z1641,Z1641⟩,⟨(R (R Z2506 u80 80) u108 108),Z6666,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3713⟩,⟨⟨Z909,Z5380,Z909,Z909⟩,⟨(R u99 Z1848 99),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u54 Z2729 54),Z6976,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4720 u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5514,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6148,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z428 65),(R Z5015 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5622 u56 56) u120 120),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6436 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5737 u127 127),Z1729,Z1729⟩,⟨Z2576,Z6710,Z2576,Z2576⟩,Z3784⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5414 u117 117) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1893,(R (R Z5866 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2843,(R Z7114 u108 108),Z2843,Z2843⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4396,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,Z5441,Z1054,Z1054⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z7309,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4951 u78 78) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R (R Z5548 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6218 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3319⟩,⟨⟨Z538,(R (R (R Z5044 u56 56) u78 78) u120 120),Z538,Z538⟩,⟨Z1553,(R Z5652 u127 127),Z1553,Z1553⟩,⟨Z2415,Z6512,Z2415,Z2415⟩,Z3570⟩,⟨⟨Z811,(R Z5339 u127 127),Z811,Z811⟩,⟨Z1764,(R (R Z5771 u56 56) u120 120),Z1764,Z1764⟩,⟨(R u99 Z2649 99),(R Z6874 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3862⟩⟩,⟨⟨⟨Z35,Z4524,Z35,Z35⟩,⟨Z1105,Z5476,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6036,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3018,(R Z7843 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z334,(R (R (R Z4976 u56 56) u78 78) u120 120),Z334,Z334⟩,⟨Z1296,(R Z5580 u127 127),Z1296,Z1296⟩,⟨(R u99 Z2233 99),Z6288,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3359⟩,⟨⟨Z599,Z5237,Z599,Z599⟩,⟨(R Z1601 u127 127),Z5680,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,Z6594,Z2454,Z2454⟩,Z3616⟩,⟨⟨(R Z885 u20 20),Z5364,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,Z5817,Z1831,Z1831⟩,⟨(R u84 Z2696 84),Z6898,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4069 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4664 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R (R Z5500 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6094,Z2058,Z2058⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1373 92),(R Z5604 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u12 Z2257 12),Z6396,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3445⟩,⟨⟨(R u16 Z653 16),Z5272,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5705 u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2518 57),Z6678,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R Z938 u20 20),(R (R Z5387 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,(R Z5842 u127 127),Z1857,Z1857⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7047,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5519,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z6160,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z446,(R (R Z5020 u78 78) u127 127),Z446,Z446⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5629 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,Z6446,Z2344,Z2344⟩,Z3517⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R Z5743 u117 117),Z1744,Z1744⟩,⟨Z2590,Z6731,Z2590,Z2590⟩,Z3800⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z5419,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1899,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1899,Z1899⟩,⟨(R Z2850 u56 56),Z7142,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4412 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u117 117),(R Z5450 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u118 118),Z6008,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2957 121),Z7634,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4958 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5559,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u108 108),Z6228,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3324⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1566,Z5661,Z1566,Z1566⟩,⟨Z2427,(R Z6520 u108 108),Z2427,Z2427⟩,Z3577⟩,⟨⟨(R u1 Z823 1),(R Z5348 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1797 99),(R Z5778 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2658 99),(R Z6879 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4552 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5483,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6050,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),(R Z4980 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5584 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2245,Z6354,Z2245,Z2245⟩,Z3378⟩,⟨⟨Z615,Z5247,Z615,Z615⟩,⟨(R Z1605 u127 127),Z5687,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u16 Z2472 16),Z6610,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3656⟩,⟨⟨Z897,(R (R Z5370 u56 56) u120 120),Z897,Z897⟩,⟨Z1835,(R Z5822 u127 127),Z1835,Z1835⟩,⟨(R u84 Z2707 84),(R Z6913 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4684 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6114,Z2071,Z2071⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5005 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5611,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u12 Z2261 12),Z6408,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3469⟩,⟨⟨Z705,Z5278,Z705,Z705⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5716 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2547 121),Z6688,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨(R u84 Z948 84),Z5398,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7054,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4228⟩⟩,⟨⟨⟨Z268,(R Z4924 u78 78),Z268,Z268⟩,⟨(R Z1203 u20 20),(R Z5531 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6168,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z459,(R Z5029 u78 78),Z459,Z459⟩,⟨Z1484,(R (R Z5635 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z6460,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩,⟨⟨(R u16 Z761 16),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1752,(R Z5748 u117 117),Z1752,Z1752⟩,⟨(R Z2608 u118 118),Z6746,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3824⟩,⟨⟨(R u84 Z1015 84),Z5424,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1921 u117 117),Z5960,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7167 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5458,Z1079,Z1079⟩,⟨Z1977,(R Z6016 u108 108),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7791 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4965 u78 78) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1270 121),(R (R Z5569 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u108 108),Z6248,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3333⟩,⟨⟨(R u12 Z550 12),Z5197,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1574,(R (R Z5669 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2434,Z6532,Z2434,Z2434⟩,Z3593⟩,⟨⟨(R u65 Z849 65),Z5352,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩,Z3882⟩⟩,⟨⟨⟨Z61,Z4596,Z61,Z61⟩,⟨(R Z1125 u118 118),Z5488,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z6058,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4985 u78 78),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1339,Z5590,Z1339,Z1339⟩,⟨(R u12 Z2249 12),Z6368,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3386⟩,⟨⟨Z625,Z5256,Z625,Z625⟩,⟨(R u92 Z1633 92),(R Z5692 u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6656,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3689⟩,⟨⟨(R u84 Z905 84),Z5375,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1839 u35 35),(R (R (R Z5832 u56 56) u117 117) u120 120),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u54 Z2720 54),Z6923,(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z4093 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1161 71),Z5510,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),Z6126,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u92 Z3115 92)⟩,⟨⟨(R u65 Z421 65),(R Z5010 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5616 u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,Z3491⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5289 u56 56) u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨Z2563,(R Z6698 u108 108),Z2563,Z2563⟩,Z3762⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5405 u56 56) u120 120),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1879,(R (R Z5859 u117 117) u127 127),Z1879,Z1879⟩,⟨Z2837,(R Z7064 u108 108),Z2837,Z2837⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨Z292,(R Z4939 u78 78),Z292,Z292⟩,⟨(R (R Z1207 u20 20) u56 56),Z5535,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5035 u78 78) u127 127),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1497,(R (R Z5640 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u126 Z2388 126),(R Z6480 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3548⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z5319,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1756,Z5754,Z1756,Z1756⟩,⟨Z2613,Z6762,Z2613,Z2613⟩,Z3835⟩,⟨⟨Z1025,Z5429,Z1025,Z1025⟩,⟨(R u54 Z1927 54),Z5974,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2941 57),(R Z7211 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,Z5437,Z1047,Z1047⟩,⟨Z1937,Z5984,Z1937,Z1937⟩,⟨(R u121 Z2950 121),(R Z7287 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4946 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1222,(R Z5541 u127 127),Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),Z6212,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u12 Z503 12),(R Z5040 u78 78),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1535 126),(R (R Z5649 u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2407,Z6500,Z2407,Z2407⟩,Z3566⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5329,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1761,(R (R Z5765 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u99 Z2642 99),(R Z6859 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4467 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 Z1089 54),(R Z5469 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1993 7),Z6028,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7813 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4972 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2213 u35 35),Z6276,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3351⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z5222,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1590,(R (R Z5677 u56 56) u120 120),Z1590,Z1590⟩,⟨(R Z2451 u127 127),(R Z6586 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3613⟩,⟨⟨Z873,(R (R Z5360 u56 56) u120 120),Z873,Z873⟩,⟨Z1818,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1818,Z1818⟩,⟨(R (R Z2691 u20 20) u56 56),Z6895,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,(R Z4060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4640 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5496 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),Z6084,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z364 71),(R Z4993 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5601,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,(R Z6386 u108 108),Z2254,Z2254⟩,Z3428⟩,⟨⟨(R Z649 u78 78),Z5266,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1656 u80 80),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2507,Z6668,Z2507,Z2507⟩,Z3715⟩,⟨⟨Z915,(R Z5381 u127 127),Z915,Z915⟩,⟨(R u99 Z1850 99),(R Z5839 u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2732,Z6983,Z2732,Z2732⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4721 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5515,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5017 u78 78) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1458,(R Z5624 u127 127),Z1458,Z1458⟩,⟨(R Z2321 u61 61),Z6438,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3503⟩,⟨⟨(R u7 Z725 7),(R Z5299 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1733,(R Z5739 u117 117),Z1733,Z1733⟩,⟨(R u54 Z2579 54),Z6712,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3789⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5415 u56 56) u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1894,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1894,Z1894⟩,⟨(R Z2847 u56 56),(R Z7124 u108 108),(R Z2847 u56 56),(R Z2847 u56 56)⟩,(R (R Z4301 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4405 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,(R Z5442 u127 127),Z1070,Z1070⟩,⟨Z1963,Z5996,Z1963,Z1963⟩,⟨(R u121 Z2954 121),Z7503,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4952 u78 78),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u57 Z1242 57),Z5553,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2167,(R Z6220 u108 108),Z2167,Z2167⟩,Z3320⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5046 u78 78) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1554,Z5656,Z1554,Z1554⟩,⟨Z2423,Z6514,Z2423,Z2423⟩,Z3572⟩,⟨⟨(R u1 Z814 1),Z5341,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1793 99),Z5772,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2651 99),Z6875,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4543 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R Z5477 u117 117),Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z6040,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z7844 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4977 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),Z6292,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3372⟩,⟨⟨Z603,(R Z5243 u117 117),Z603,Z603⟩,⟨(R Z1602 u127 127),(R (R Z5684 u56 56) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2459,Z6596,Z2459,Z2459⟩,Z3619⟩,⟨⟨(R Z887 u20 20),Z5366,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,(R Z5819 u117 117),Z1832,Z1832⟩,⟨Z2700,Z6899,Z2700,Z2700⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5502 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6100,Z2061,Z2061⟩,Z3071⟩,⟨⟨(R Z386 u80 80),(R (R Z5001 u78 78) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u92 Z1375 92),(R (R Z5605 u56 56) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u12 Z2258 12),Z6398,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3446⟩,⟨⟨(R u16 Z654 16),(R (R Z5274 u56 56) u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1692 65),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6680,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R Z940 u20 20),(R Z5393 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,(R (R Z5844 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7048,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,(R Z5520 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2112 121),Z6162,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u12 Z452 12),(R Z5023 u78 78),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5630,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R Z5308 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R (R Z5744 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2596,Z6732,Z2596,Z2596⟩,Z3805⟩,⟨⟨(R u84 Z1012 84),Z5421,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1902,Z5954,Z1902,Z1902⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7148 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u117 117),(R (R Z5451 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1974 u118 118),Z6010,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2958 121),(R Z7729 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4960 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1253 57),(R Z5562 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2185 u108 108),Z6232,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3325⟩,⟨⟨(R Z545 u67 67),(R (R (R Z5054 u56 56) u78 78) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1569,Z5665,Z1569,Z1569⟩,⟨Z2428,Z6524,Z2428,Z2428⟩,Z3579⟩,⟨⟨(R u65 Z843 65),(R (R Z5349 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1799 99),(R (R Z5780 u56 56) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2659 99),Z6884,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R Z5484 u117 117),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6052,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4981 u78 78),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u92 Z1317 92),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u12 Z2246 12),Z6356,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3382⟩,⟨⟨Z620,Z5248,Z620,Z620⟩,⟨Z1606,(R Z5689 u117 117),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6614 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R u84 Z901 84),Z5371,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,(R (R Z5825 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u84 Z2708 84),Z6918,(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R Z4089 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4697 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5506 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z6118,Z2074,Z2074⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z402 1),(R Z5006 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1424 92),(R Z5613 u117 117),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u12 Z2262 12),Z6414,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3472⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5279,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5722 u56 56) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2548 121),(R Z6690 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨(R u84 Z952 84),(R (R Z5400 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1873,(R Z5852 u127 127),Z1873,Z1873⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7056,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4934 u56 56) u78 78) u120 120),Z269,Z269⟩,⟨(R (R Z1204 u20 20) u56 56),Z5532,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),Z6172,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨Z476,(R (R Z5032 u78 78) u117 117),Z476,Z476⟩,⟨Z1487,Z5636,Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨(R u16 Z762 16),Z5313,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1753,(R (R Z5749 u117 117) u127 127),Z1753,Z1753⟩,⟨Z2610,Z6753,Z2610,Z2610⟩,Z3825⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z5425,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z1923 u117 117),Z5962,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7168 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4437,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u54 Z1080 54),Z5459,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1981 7),Z6020,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z7808 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4966 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1271 121),Z5570,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,Z3334⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z5204 u117 117),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1577,Z5670,Z1577,Z1577⟩,⟨Z2438,Z6572,Z2438,Z2438⟩,Z3595⟩,⟨⟨(R u65 Z851 65),Z5353,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5796,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4611 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u118 118),(R Z5490 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,(R u57 Z3034 57)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4987 u78 78) u117 117),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1341,Z5591,Z1341,Z1341⟩,⟨Z2250,Z6370,Z2250,Z2250⟩,Z3388⟩,⟨⟨Z641,Z5261,Z641,Z641⟩,⟨Z1634,Z5693,Z1634,Z1634⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6658 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3696⟩,⟨⟨(R u84 Z906 84),Z5376,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1843 u35 35),(R Z5833 u117 117),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u54 Z2722 54),(R Z6928 u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1163 71),Z5511,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),Z6128,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z422 65),(R (R Z5011 u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5618,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6430,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u7 Z716 7),Z5292,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5734 u117 117),Z1723,Z1723⟩,⟨Z2564,(R Z6700 u108 108),Z2564,Z2564⟩,Z3763⟩,⟨⟨(R u84 Z999 84),(R Z5407 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1883,(R (R Z5860 u56 56) u120 120),Z1883,Z1883⟩,⟨Z2839,(R Z7091 u108 108),Z2839,Z2839⟩,Z4260⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z4941 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1209 84),Z5536,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z5036 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1498,(R Z5642 u127 127),Z1498,Z1498⟩,⟨(R u126 Z2391 126),Z6484,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨(R u16 Z772 16),(R Z5323 u117 117),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1757,Z5755,Z1757,Z1757⟩,⟨Z2620,(R Z6775 u108 108),Z2620,Z2620⟩,Z3837⟩,⟨⟨Z1032,(R Z5430 u127 127),Z1032,Z1032⟩,⟨Z1928,Z5976,Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z7223 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4368 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4388,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,(R Z5439 u117 117),Z1049,Z1049⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z7288 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),Z5544,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2160 u58 58),Z6214,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z519,(R (R Z5041 u78 78) u127 127),Z519,Z519⟩,⟨(R u126 Z1541 126),(R (R Z5650 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,Z6502,Z2409,Z2409⟩,Z3568⟩,⟨⟨(R u16 Z778 16),Z5334,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1762,Z5768,Z1762,Z1762⟩,⟨(R u99 Z2645 99),Z6860,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4468 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1092 54),(R (R Z5470 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7837 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4973 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5576 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u99 Z2226 99),(R Z6280 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3353⟩,⟨⟨(R u12 Z561 12),Z5227,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1591,Z5678,Z1591,Z1591⟩,⟨(R Z2452 u127 127),(R Z6588 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3614⟩,⟨⟨Z882,Z5361,Z882,Z882⟩,⟨Z1829,(R (R Z5814 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2694,Z6896,Z2694,Z2694⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5498 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z6086 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z366 71),(R Z4995 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1370 92),Z5602,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u12 Z2255 12),Z6392,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3441⟩,⟨⟨(R Z650 u78 78),(R Z5267 u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1659,(R Z5703 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z917,Z5383,Z917,Z917⟩,⟨(R u99 Z1851 99),(R (R Z5840 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2735,Z7037,Z2735,Z2735⟩,(R (R Z4120 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4723 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5517 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6152,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3199 126)⟩,⟨⟨Z436,(R (R (R Z5018 u56 56) u78 78) u120 120),Z436,Z436⟩,⟨Z1461,Z5625,Z1461,Z1461⟩,⟨Z2336,Z6440,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R Z5300 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,(R (R Z5740 u56 56) u120 120),Z1741,Z1741⟩,⟨(R Z2584 u58 58),Z6713,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3795⟩,⟨⟨(R u84 Z1008 84),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1895,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1895,Z1895⟩,⟨(R Z2848 u56 56),Z7139,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4303 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4408 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),Z5443,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1965,Z5998,Z1965,Z1965⟩,⟨(R u121 Z2955 121),Z7513,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4953 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),(R Z5555 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,Z6224,Z2171,Z2171⟩,Z3321⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z5048 u56 56) u78 78) u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1557,(R Z5659 u117 117),Z1557,Z1557⟩,⟨Z2425,Z6516,Z2425,Z2425⟩,Z3574⟩,⟨⟨(R u1 Z817 1),Z5342,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1794 99),(R (R Z5776 u56 56) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2655 99),Z6876,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4544 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R (R Z5478 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6046,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7849 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4978 u78 78) u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5582 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,Z3373⟩,⟨⟨Z606,(R (R Z5244 u56 56) u120 120),Z606,Z606⟩,⟨(R Z1603 u127 127),Z5685,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u16 Z2461 16),Z6600,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3620⟩,⟨⟨(R u84 Z891 84),Z5367,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,(R (R Z5820 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u84 Z2701 84),Z6900,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4081 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4681 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,Z6104,Z2067,Z2067⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z387,(R Z5002 u78 78),Z387,Z387⟩,⟨Z1384,Z5606,Z1384,Z1384⟩,⟨Z2259,Z6400,Z2259,Z2259⟩,Z3452⟩,⟨⟨(R u16 Z663 16),Z5275,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6682,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R Z942 u20 20),(R (R Z5394 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1863,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1863,Z1863⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7049 u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4220⟩⟩,⟨⟨⟨Z247,(R Z4732 u127 127),Z247,Z247⟩,⟨Z1182,Z5525,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6164,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u12 Z453 12),(R (R Z5025 u78 78) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5631 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,Z6450,Z2346,Z2346⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R (R Z5309 u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,(R Z5746 u127 127),Z1749,Z1749⟩,⟨Z2602,Z6739,Z2602,Z2602⟩,Z3821⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z5422,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1919,Z5956,Z1919,Z1919⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7159 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4420 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5453 u127 127),Z1076,Z1076⟩,⟨(R Z1975 u118 118),Z6012,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2959 121),(R Z7787 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4962 u78 78) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1265 121),(R (R Z5563 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u108 108),Z6240,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3326⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1571,Z5666,Z1571,Z1571⟩,⟨Z2429,Z6526,Z2429,Z2429⟩,Z3589⟩,⟨⟨(R u65 Z845 65),Z5350,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1805 99),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2661,Z6885,Z2661,Z2661⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4579 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R (R Z5485 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6054,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z340 7),(R Z4982 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,Z5587,Z1322,Z1322⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,Z3384⟩,⟨⟨Z621,(R Z5254 u117 117),Z621,Z621⟩,⟨(R u16 Z1614 16),(R (R Z5690 u56 56) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2488,Z6622,Z2488,Z2488⟩,Z3668⟩,⟨⟨(R u84 Z902 84),(R Z5372 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R Z5828 u117 117),Z1837,Z1837⟩,⟨(R u84 Z2712 84),Z6920,(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4699 u56 56) u120 120),Z141,Z141⟩,⟨(R u7 Z1149 7),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6120,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u92 Z3104 92)⟩,⟨⟨(R u65 Z415 65),(R (R Z5008 u78 78) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5614 u56 56) u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,Z3488⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5282 u56 56) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5729 u56 56) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2556 u117 117),(R Z6692 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3756⟩,⟨⟨Z958,Z5401,Z958,Z958⟩,⟨Z1874,(R (R Z5854 u56 56) u120 120),Z1874,Z1874⟩,⟨Z2825,Z7057,Z2825,Z2825⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,(R Z4937 u78 78),Z270,Z270⟩,⟨(R (R Z1205 u20 20) u56 56),Z5533,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z6180,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3231⟩,⟨⟨Z486,(R (R (R Z5033 u56 56) u78 78) u120 120),Z486,Z486⟩,⟨Z1495,(R Z5637 u127 127),Z1495,Z1495⟩,⟨(R u126 Z2382 126),Z6476,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R u16 Z768 16),Z5314,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1754,(R (R Z5750 u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2611 u118 118),Z6755,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3830⟩,⟨⟨(R u84 Z1019 84),(R Z5427 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7169 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4455 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5460 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6022,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z7809,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4968 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R Z5571 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2202,Z6260,Z2202,Z2202⟩,Z3337⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R Z5205 u56 56) u120 120),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1580,(R Z5671 u127 127),Z1580,Z1580⟩,⟨Z2440,Z6580,Z2440,Z2440⟩,Z3596⟩,⟨⟨(R u65 Z853 65),Z5354,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5799 u56 56) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2674,Z6890,Z2674,Z2674⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u118 118),(R (R Z5491 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2041,Z6068,Z2041,Z2041⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5594 u117 117),Z1358,Z1358⟩,⟨(R u12 Z2251 12),Z6380,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3390⟩,⟨⟨Z644,Z5262,Z644,Z644⟩,⟨(R u92 Z1637 92),(R (R Z5695 u56 56) u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2504 u80 80),(R Z6660 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3707⟩,⟨⟨Z907,Z5377,Z907,Z907⟩,⟨(R u99 Z1845 99),(R (R Z5834 u117 117) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u54 Z2723 54),Z6950,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5512,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),Z6136,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z424 65),(R Z5013 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5619,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6432,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R Z5294 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R (R Z5735 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u54 Z2567 54),Z6702,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3776⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5409 u56 56) u120 120),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1885,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1885,Z1885⟩,⟨Z2840,(R Z7103 u108 108),Z2840,Z2840⟩,Z4264⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z4942 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1210,Z5537,Z1210,Z1210⟩,⟨Z2131,Z6192,Z2131,Z2131⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z490 u76 76),(R Z5037 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1499,(R (R Z5644 u56 56) u120 120),Z1499,Z1499⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,Z3551⟩,⟨⟨(R u16 Z773 16),(R (R Z5324 u56 56) u120 120),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1758,(R (R Z5758 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2626,(R Z6835 u108 108),Z2626,Z2626⟩,Z3840⟩,⟨⟨Z1038,Z5434,Z1038,Z1038⟩,⟨(R u54 Z1930 54),Z5978,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2947 57),(R Z7234 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4369⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27063 ok27063)
