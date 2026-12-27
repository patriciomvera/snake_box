import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s15831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053954470507790412) (lf 57349) (lf 57349)) (lf 16040468655) (lf 15101304989) (lf 1116998270033264704)) (node (node (lf 7527046280383705464964) (lf 765688905285763084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1414164371814629418) (lf 15638257865) (lf 954873082634993692)) (node (lf 188437) (lf 117111747322053) (lf 17248936159) (lf 918833287546896436)) (node (lf 11611185285) (lf 14966972615) (lf 3260753) (lf 1008908578629353530))) (node (node (node (lf 7158066364012550996100) (lf 9150621005030519259220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879686289) (lf 14967070879) (lf 119856096378970)) (node (node (lf 1187857) (lf 101165002129428) (lf 1187857) (lf 1187857)) (lf 12953559213) (lf 925797) (lf 1035913683048103964)) (node (lf 8043492070650799079562) (lf 110514274869385) (lf 3482023) (lf 1116991671688364084)) (node (lf 11879620745) (lf 1728595) (lf 3457393) (lf 9150539929242110165056))) (node (node (node (lf 13221798021) (lf 123152819322976) (lf 13221798021) (lf 13221798021)) (lf 169328347856932) (lf 140752589652176) (lf 126452897808486)) (node (node (lf 1204243) (lf 127555697704992) (lf 1204243) (lf 1204243)) (lf 12819292319) (lf 62129856716849) (lf 9150503889449974857772)) (node (lf 990895282651873420) (lf 129207314800843) (lf 3522845) (lf 954863184077553718)) (node (lf 129204361732267) (lf 1098999269653364884) (lf 85770967482396) (lf 1117009269243183188))) (node (node (node (lf 1155211) (lf 828744803935240200) (lf 1155211) (lf 1155211)) (lf 105015642841239) (lf 57731273252903) (lf 810733701544968220)) (node (node (lf 117110136283283) (lf 1044942878038360132) (lf 117110136283283) (lf 117110136283283)) (lf 5033746499) (lf 2007253) (lf 1116987273641852972)) (node (lf 6510092321) (lf 936861435992506508) (lf 3506491) (lf 981894682412531770)) (node (lf 97318390292621) (lf 52232909840411) (lf 954862086109429812) (lf 8265096220299510841420)))) (node (node (node (node (lf 1204357) (lf 981901273710936148) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 1826911) (lf 13422911588)) (node (node (lf 1187975) (lf 909828289194442764) (lf 1187975) (lf 1187975)) (lf 105015911276699) (lf 131407411962059) (lf 7822338307344378200092)) (node (lf 2214764553) (lf 954873085387358340) (lf 17181819070) (lf 954862084565925940)) (node (lf 1368103) (lf 62128917192781) (lf 3539285) (lf 1035930176393625658))) (node (node (node (lf 1409392645) (lf 1008926170010091610) (lf 1409392645) (lf 1409392645)) (lf 3691421747) (lf 1826975) (lf 119856096477274)) (node (node (lf 5435957261) (lf 1044936278552674324) (lf 5435957261) (lf 5435957261)) (lf 12684992669) (lf 827437) (lf 1116978477548830748)) (node (lf 18143888236565) (lf 128106595131529) (lf 3195149) (lf 864791191529979958)) (node (lf 15637717129) (lf 14295916739) (lf 3408249) (lf 9150593972437638709312))) (node (node (node (lf 1122439) (lf 1117015860944175200) (lf 1122439) (lf 1122439)) (lf 99517816152213) (lf 15504007331) (lf 128652189499498)) (node (node (lf 14161191059) (lf 828759099599880230) (lf 14161191059) (lf 14161191059)) (lf 175926223028256) (lf 13577312605488242360368) (lf 9150539918246993887276)) (node (lf 4228128799) (lf 8634058124478159274122) (lf 3195179) (lf 1008906378800791606)) (node (lf 129205167022243) (lf 14967005335) (lf 1116978478823964700) (lf 123158724903008))) (node (node (node (lf 1155085) (lf 1071931485487104008) (lf 1155085) (lf 1155085)) (lf 828762948696850582) (lf 1071984270166999238) (lf 8043600157037493141532)) (node (node (lf 117110136283269) (lf 1044949475108126800) (lf 117110136283269) (lf 117110136283269)) (lf 15235326147) (lf 2039929) (lf 8264979113515059462196)) (node (lf 12013838499) (lf 5436465227) (lf 3440961) (lf 1117002671233892410)) (node (lf 846773498580123788) (lf 122610245001371) (lf 98965375549492) (lf 8486484170782192386124)))) (node (node (node (node (lf 1335431) (lf 8634085149367948017748) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 123710025195727) (lf 112159514984524)) (node (node (lf 1302667) (lf 6051207677487115059220) (lf 1302667) (lf 1302667)) (lf 855787295844221082) (lf 130857656139946) (lf 8265096193911231774748)) (node (lf 1269787) (lf 127007083520195) (lf 2105593) (lf 1008905279289163828)) (node (lf 15503646887) (lf 123709085573321) (lf 3162463) (lf 981894682815184960))) (node (node (node (lf 10000343173) (lf 9150593986731289870426) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 53332689952801) (lf 126452897726564)) (node (node (lf 5436088337) (lf 828753600967917590) (lf 5436088337) (lf 5436088337)) (lf 12953575611) (lf 16040943847) (lf 819749697698054188)) (node (lf 1279039888305635348) (lf 1044949476249747592) (lf 3326223) (lf 109963377508406)) (node (lf 1044936280432230564) (lf 1728659) (lf 3539321) (lf 1035933474928508992))) (node (node (node (lf 1188959098322862084) (lf 136347495825508) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 9002857884217955877012) (lf 7047258211) (lf 6641602571436743295004)) (node (node (lf 14161240211) (lf 909828290939273254) (lf 14161240211) (lf 14161240211)) (lf 9445602264933595545776) (lf 2007267) (lf 1008900882047959084)) (node (lf 12819095707) (lf 42336231399437) (lf 3424565) (lf 100063075139638)) (node (lf 1417261) (lf 14094483606) (lf 918828891312324652) (lf 126457259802724))) (node (node (node (lf 95117487743109) (lf 6051198665889813790732) (lf 95117487743109) (lf 95117487743109)) (lf 12416639157) (lf 1071983720075411622) (lf 8043618171436002656284)) (node (lf 954862087049461892) (lf 14161633475) (lf 140754200461496) (lf 864790092018352180)) (node (lf 15235113123) (lf 5302214727) (lf 3162439) (lf 9150503897146556252218)) (node (lf 4228259887) (lf 990912328639266970) (lf 100064618741814) (lf 8634085144969901506636)))) (node (node (node (node (lf 1597579) (lf 1053958868151599188) (lf 1597579) (lf 1597579)) (lf 11879702701) (lf 15101321423) (lf 1117004867103031372)) (node (node (lf 1695879) (lf 6493947549655459119124) (lf 1695879) (lf 1695879)) (lf 12685107381) (lf 925803) (lf 9150539909450900865052)) (node (lf 120407194837147) (lf 15503777987) (lf 17249018049) (lf 98963563511860)) (node (lf 12416589991) (lf 1008921229322191048) (lf 3514795) (lf 918839884616663104))) (node (node (node (lf 11074117765) (lf 1053962167089184858) (lf 11074117765) (lf 11074117765)) (lf 12282388643) (lf 123709958095056) (lf 9060614244)) (node (node (lf 14026940557) (lf 828753601236353050) (lf 14026940557) (lf 14026940557)) (lf 12819325111) (lf 16040943791) (lf 109962706321452)) (node (lf 121506572181645) (lf 129206509478091) (lf 3375389) (lf 8043735279319965663286)) (node (lf 1400875) (lf 1531270608053633044) (lf 3383707) (lf 1117004871196672076))) (node (node (node (lf 106507) (lf 5534689829625983565832) (lf 106507) (lf 106507)) (lf 11437512784544503578646) (lf 13134550210374361710628) (lf 7527082315773431414812)) (node (node (lf 5704687637) (lf 1071957877524906022) (lf 5704687637) (lf 5704687637)) (lf 1153027620096901296) (lf 1859763) (lf 1116987273641754668)) (node (lf 14966841503) (lf 112713566560397) (lf 3424567) (lf 1116992771199991862)) (node (lf 26941055082509) (lf 794709) (lf 94567328940076) (lf 126457259884646))) (node (node (node (lf 95118293049477) (lf 5682272791614206427148) (lf 95118293049477) (lf 95118293049477)) (lf 16711622837) (lf 66528037642343) (lf 900825489059872796)) (node (lf 12282224791) (lf 55531042086981) (lf 2007261) (lf 109963243192372)) (node (lf 55528894341157) (lf 16040730831) (lf 3195211) (lf 9150539925943575281722)) (node (lf 4228243495) (lf 14832853197) (lf 102263641997370) (lf 112157703045196))))) (node (node (node (node (node (lf 548869) (lf 9150639015030982262860) (lf 548869) (lf 548869)) (lf 11745452199) (lf 14832804045) (lf 116561655423060)) (node (node (lf 7527046286980775231620) (lf 855760899175350284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1414164371814629402) (lf 16712016073) (lf 1008916278163537948)) (node (lf 2214780937) (lf 117111478853765) (lf 17248805055) (lf 8043735278220454035508)) (node (lf 12148056197) (lf 16040714439) (lf 3293521) (lf 9150593969139103825978))) (node (node (node (lf 872488965) (lf 1053958868554301524) (lf 872488965) (lf 872488965)) (lf 106114751766673) (lf 14967070927) (lf 1035947770123173978)) (node (node (lf 1140957193) (lf 855765297221861396) (lf 1140957193) (lf 1140957193)) (lf 12953559197) (lf 925773) (lf 85769423978524)) (node (lf 8043618172539944263818) (lf 128107132035271) (lf 3383707) (lf 7822257256844736544822)) (node (lf 15637815461) (lf 6107603027) (lf 3359091) (lf 9150566950839874437184))) (node (node (node (lf 73735) (lf 1117015860944076896) (lf 73735) (lf 73735)) (lf 169328347856916) (lf 6913040483) (lf 126453166243942)) (node (node (lf 10134659219) (lf 1044949469739221024) (lf 10134659219) (lf 10134659219)) (lf 7084410014100092207262) (lf 7584161841) (lf 8265096202707324796972)) (node (lf 8117414155484147122316) (lf 129207314768067) (lf 3178785) (lf 981884781036519478)) (node (lf 102815948431523) (lf 1098995421161226388) (lf 85771235917852) (lf 1008926176720978010))) (node (node (node (lf 1269899) (lf 8559964864919107715080) (lf 1269899) (lf 1269899)) (lf 105015642742935) (lf 128108608643271) (lf 810733702350274588)) (node (node (lf 99516339626117) (lf 1071965575314260038) (lf 99516339626117) (lf 99516339626117)) (lf 13356277955) (lf 2007221) (lf 6863008549512073887796)) (node (lf 87046201075363972919820304) (lf 990906280989769868) (lf 3350935) (lf 1008916280176803898)) (node (lf 95119232770189) (lf 1558297154224275482) (lf 981883684142137396) (lf 954875277900152908)))) (node (node (node (node (lf 1335429) (lf 981901274516242516) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 12913153249393756454942) (lf 126457260073062)) (node (node (lf 1302673) (lf 936849886958714892) (lf 1302673) (lf 1302673)) (lf 105015911211163) (lf 131407411962027) (lf 918820092602056732)) (node (lf 270357) (lf 954875284410613892) (lf 17181687998) (lf 8265123228703135580212)) (node (lf 10846928735012479320070) (lf 12396644407632502292496) (lf 3359067) (lf 1053944574903140410))) (node (node (node (lf 2483134469) (lf 8486511200076538052698) (lf 2483134469) (lf 2483134469)) (lf 3959857203) (lf 1843297) (lf 1117012563684425818)) (node (node (lf 3288473609) (lf 101165136347158) (lf 3288473609) (lf 3288473609)) (lf 7084401006900703232156) (lf 630829) (lf 7822230229749414133804)) (node (lf 18143888236557) (lf 1044949476249747652) (lf 3326221) (lf 981894682144096310)) (node (lf 12416589961) (lf 14295916691) (lf 3424633) (lf 1035933474257403968))) (node (node (node (lf 1237127) (lf 1117019159478976612) (lf 1237127) (lf 1237127)) (lf 9002857885867424759972) (lf 15772442819) (lf 1117021359777448042)) (node (node (lf 10403111059) (lf 855785095410728998) (lf 10403111059) (lf 10403111059)) (lf 1441187619047604256) (lf 974931) (lf 981879283478380588)) (node (lf 6375612447) (lf 1679437) (lf 3211569) (lf 1008906379606097974)) (node (lf 6862972516324592599178) (lf 14966907031) (lf 810742500255236140) (lf 1053965471529648224))) (node (node (node (lf 81000833945388945089052676) (lf 828753600028393480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 855785096552431766) (lf 1071984270166999206) (lf 819740900799725596)) (node (lf 810733704834072708) (lf 13624729795) (lf 206716307161192) (lf 837768494254080052)) (node (lf 15235063971) (lf 5436465223) (lf 3506497) (lf 918836585276473402)) (node (lf 846771849111306380) (lf 999920078253867210) (lf 1116991672963498036) (lf 8634058123372137234508)))) (node (node (node (node (lf 1597575) (lf 1008922872280514644) (lf 1597575) (lf 1597575)) (lf 62126769446959) (lf 15101321435) (lf 1035940073541779532)) (node (node (lf 1433739) (lf 828744804740546580) (lf 1433739) (lf 1433739)) (lf 855787295844155546) (lf 130857655943338) (lf 954848889621086236)) (node (lf 50031738724379) (lf 13893181639) (lf 2105569) (lf 1008905280094470196)) (node (lf 8486322024707295297670) (lf 123709085556937) (lf 3277151) (lf 109964048498752))) (node (node (node (lf 11074084997) (lf 119854284439642) (lf 11074084997) (lf 11074084997)) (lf 12148170915) (lf 6510223393) (lf 126453166162020)) (node (node (lf 5436219409) (lf 738675003700281370) (lf 5436219409) (lf 5436219409)) (lf 12953575607) (lf 131407411994831) (lf 837764095402262572)) (node (lf 1279039888305635340) (lf 1044949476249731208) (lf 3162395) (lf 918834386253217846)) (node (lf 1044931881714614408) (lf 14698569923) (lf 3187075) (lf 1116998268758130752))) (node (node (node (lf 13490004101) (lf 1117019159479058534) (lf 13490004101) (lf 13490004101)) (lf 9002857885867424645268) (lf 6778806309) (lf 7822194192156302082076)) (node (node (lf 1220629) (lf 936849888703545382) (lf 1220629) (lf 1220629)) (lf 1153027620231151800) (lf 2007251) (lf 9150593961442522431532)) (node (lf 14966579355) (lf 5167996941) (lf 3506485) (lf 1116992771199893558)) (node (lf 26941055131661) (lf 14899789974) (lf 954857688062918700) (lf 128656283091044))) (node (node (node (lf 95118293082253) (lf 6272559594774731063308) (lf 95118293082253) (lf 95118293082253)) (lf 12953526455) (lf 1908841) (lf 837755299309240348)) (node (lf 7822230220957683957892) (lf 15235375299) (lf 136905574121656) (lf 9150449850652492824628)) (node (lf 8338730055520019054755) (lf 14027448523) (lf 3211591) (lf 8043735281518988918842)) (node (lf 7449485359) (lf 999919527894007962) (lf 1116992772475125814) (lf 1008918474234003532)))) (node (node (node (node (lf 1335443) (lf 116555749556308) (lf 1335443) (lf 1335443)) (lf 106114751783085) (lf 15101321375) (lf 116557293060180)) (node (node (lf 1433759) (lf 828747003763834900) (lf 1433759) (lf 1433759)) (lf 12685107373) (lf 876645) (lf 981870488190664732)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 17248821441) (lf 1116991671688265780)) (node (lf 12416508041) (lf 1008921229322190992) (lf 3391845) (lf 954868680830386240))) (node (node (node (lf 13221601413) (lf 1117012562409291866) (lf 13221601413) (lf 13221601413)) (lf 12282388627) (lf 140752589668572) (lf 9329049700)) (node (node (lf 11879456905) (lf 101166210138144) (lf 11879456905) (lf 11879456905)) (lf 12819325103) (lf 16040911055) (lf 109962706419756)) (node (lf 846763051944411276) (lf 129206375243971) (lf 3391773) (lf 954863183272247350)) (node (lf 58827831877675) (lf 117112149942421) (lf 774704907143184412) (lf 1008922878186094676))) (node (node (node (lf 221195) (lf 666607513789169672) (lf 221195) (lf 221195)) (lf 101717107957911) (lf 1892455) (lf 7822230220953321111580)) (node (node (lf 46732801187861) (lf 1044936280029069354) (lf 46732801187861) (lf 46732801187861)) (lf 1597507) (lf 1728691) (lf 1035922479812231212)) (node (lf 4362346525) (lf 121510062301381) (lf 3359035) (lf 900825491073138746)) (node (lf 3288703013) (lf 991317) (lf 94567060602924) (lf 1117019164847833190))) (node (node (node (lf 112711552835717) (lf 693631310576697356) (lf 112711552835717) (lf 112711552835717)) (lf 16711688377) (lf 66528037642341) (lf 864776897073512476)) (node (lf 819742003734659206) (lf 112713432342723) (lf 2007229) (lf 109963243290676)) (node (lf 11611185315) (lf 13893198023) (lf 3178833) (lf 981886980865081402)) (node (lf 11879702699) (lf 14832853149) (lf 1116994971498381370) (lf 1117004865827799116))))) (node (node (node (node (node (lf 1106053) (lf 1117004865827897420) (lf 1106053) (lf 1106053)) (lf 12819226795) (lf 14832803997) (lf 123158724870151)) (node (node (lf 81605370723245044590002182) (lf 828753600296828940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1414162721943142426) (lf 136355080093896) (lf 109961632579612)) (node (lf 270359) (lf 117111747289221) (lf 16040845503) (lf 8265096207105371308084)) (node (lf 99517413499013) (lf 16040845519) (lf 3342673) (lf 102262098395194))) (node (node (node (lf 2483101701) (lf 9150639019429028773972) (lf 2483101701) (lf 2483101701)) (lf 12953460881) (lf 14967070879) (lf 1035947770391609434)) (node (node (lf 2214731789) (lf 828752501322055700) (lf 2214731789) (lf 2214731789)) (lf 12685058221) (lf 925741) (lf 1116978477548732444)) (node (lf 8043618172539877081226) (lf 114912455614601) (lf 3178761) (lf 837769592960401462)) (node (lf 12416491657) (lf 1745107) (lf 3252619) (lf 1008911876358930496))) (node (node (node (lf 319495) (lf 1035951067114553440) (lf 319495) (lf 319495)) (lf 169328347742228) (lf 15772475619) (lf 1117019160485757030)) (node (node (lf 10403094675) (lf 828753601907441700) (lf 10403094675) (lf 10403094675)) (lf 35738356162593) (lf 7583965233) (lf 954857685714108460)) (node (lf 990895282651824268) (lf 8043708269824413548682) (lf 3277089) (lf 8486484158687564480566)) (node (lf 129204227498147) (lf 9003002017000365523092) (lf 1053928084040663068) (lf 119860190019674))) (node (node (node (lf 1400971) (lf 101164196823048) (lf 1400971) (lf 1400971)) (lf 855785096552530086) (lf 131407277777095) (lf 9150395794262824747036)) (node (node (lf 117108525670533) (lf 936859785516154954) (lf 117108525670533) (lf 117108525670533)) (lf 13624713411) (lf 8121147495) (lf 819754094939258932)) (node (lf 2886000675) (lf 990904631520952460) (lf 3375425) (lf 109963645845562)) (node (lf 846773498580123812) (lf 1558297154224209946) (lf 98965107015732) (lf 954875278705459276)))) (node (node (node (node (lf 1597573) (lf 9150566961834990714964) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 12913153249393756454942) (lf 13422878832)) (node (node (lf 1433745) (lf 1044936278015803404) (lf 1433745) (lf 1433745)) (lf 102816351084699) (lf 131407411765419) (lf 918820093407363100)) (node (lf 172041) (lf 1468216364241534982) (lf 140753462083774) (lf 981883682330198068)) (node (lf 15503515811) (lf 12396716473473078771728) (lf 3440987) (lf 9150639005135377612858))) (node (node (node (lf 4630618117) (lf 8634085152666482901082) (lf 4630618117) (lf 4630618117)) (lf 3959873587) (lf 6510338129) (lf 123154362826848)) (node (node (lf 5435957257) (lf 1044917583901622294) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 1957999) (lf 810742497637990444)) (node (lf 15944730714125) (lf 936859236700815496) (lf 3162383) (lf 109963377410102)) (node (lf 15637881009) (lf 1794259) (lf 3449251) (lf 105560633278528))) (node (node (node (lf 1368199) (lf 128650377511012) (lf 1368199) (lf 1368199)) (lf 9002857885867424759956) (lf 15772442787) (lf 136348502524016)) (node (node (lf 12013723795) (lf 882806693175001126) (lf 12013723795) (lf 12013723795)) (lf 175926222913568) (lf 679987) (lf 981879284283686956)) (node (lf 6375858207) (lf 44535388921925) (lf 3375413) (lf 1035927976699265078)) (node (lf 8633859947400709554314) (lf 14899888326) (lf 819749699241558060) (lf 123158725001312))) (node (node (node (lf 81000834017446539126980612) (lf 1044936277747367944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 855784546461073558) (lf 1044962122311188646) (lf 819740901605031964)) (node (lf 954848892909928580) (lf 14161600707) (lf 140754200461544) (lf 9150422829054728552500)) (node (lf 11476983971) (lf 6376005711) (lf 3522881) (lf 8633995063081749282874)) (node (lf 846773498580074636) (lf 999920078253867162) (lf 100064618643510) (lf 981896876469731404)))) (node (node (node (node (lf 1204363) (lf 9150593983432754987092) (lf 1204363) (lf 1204363)) (lf 62126769446957) (lf 1843423) (lf 1053954472319729740)) (node (node (lf 1695883) (lf 6051225691885624573972) (lf 1695883) (lf 1695883)) (lf 846779546229620890) (lf 129207784521898) (lf 8634031075386093895708)) (node (lf 85232590831888008332066826) (lf 127007486189767) (lf 2105537) (lf 9150593965840568942644)) (node (lf 11879637157) (lf 123709085556881) (lf 3318163) (lf 109964048597056))) (node (node (node (lf 13221568645) (lf 1117012562409193562) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 1585320401457250336) (lf 128651921014884)) (node (node (lf 9731940489) (lf 765696601867157530) (lf 9731940489) (lf 9731940489)) (lf 12953575599) (lf 131407411994799) (lf 837764096207568940)) (node (lf 1279038238836817932) (lf 99739700883462732043010058) (lf 3277083) (lf 8633995060882726027318)) (node (lf 1044936279761125512) (lf 14698569875) (lf 3219847) (lf 112163608625228))) (node (node (node (lf 13490069641) (lf 1117021358502314090) (lf 13490069641) (lf 13490069641)) (lf 1499191) (lf 7047258149) (lf 774704905331245084)) (node (node (lf 3557007381) (lf 999900283486847014) (lf 3557007381) (lf 3557007381)) (lf 1153027620231151792) (lf 2007219) (lf 1053936877919043628)) (node (lf 12819095703) (lf 44535388872717) (lf 3522869) (lf 1035927977370370102)) (node (lf 24741897609229) (lf 122059885166742) (lf 954857688331354156) (lf 13422690404))) (node (node (node (lf 112710479126669) (lf 828743704692031500) (lf 112710479126669) (lf 112710479126669)) (lf 16711622839) (lf 62129454243941) (lf 837755300114546716)) (node (lf 954862087519248516) (lf 8338874188302428700867) (lf 2105565) (lf 954873084245606452)) (node (lf 1351717) (lf 14027448519) (lf 3227975) (lf 954865382295502906)) (node (lf 3154468903) (lf 15101305051) (lf 954865384912748602) (lf 1035940071327170636)))) (node (node (node (node (lf 1597587) (lf 1117009263874310228) (lf 1597587) (lf 1597587)) (lf 12953460911) (lf 14967070927) (lf 116557561495636)) (node (node (lf 1695903) (lf 738671705165398036) (lf 1695903) (lf 1695903)) (lf 12685107357) (lf 876621) (lf 1008892085149630492)) (node (lf 120407060603027) (lf 114912455614661) (lf 3416479) (lf 1035926877858742324)) (node (lf 15637880999) (lf 1008921229322158224) (lf 3285391) (lf 8634031095177303195712))) (node (node (node (lf 11074183301) (lf 1035951066443448416) (lf 11074183301) (lf 11074183301)) (lf 12550824099) (lf 1153045214564942032) (lf 136348502524004)) (node (node (lf 14026940553) (lf 882796790993436704) (lf 14026940553) (lf 14026940553)) (lf 12819325087) (lf 16040911023) (lf 918828888695078956)) (node (lf 990878240020267148) (lf 129207314784459) (lf 3440925) (lf 8486457137089800208438)) (node (lf 90068884478223274941366282) (lf 121510330671253) (lf 810733703893778460) (lf 116561655136340))) (node (node (node (lf 352267) (lf 6051198663690790535176) (lf 352267) (lf 352267)) (lf 105015777091751) (lf 61029942616135) (lf 8043591149838238384156)) (node (node (lf 99516339626131) (lf 909834889216999492) (lf 99516339626131) (lf 99516339626131)) (lf 4765294659) (lf 134155586912434) (lf 1053936878321745964)) (node (lf 6509830173) (lf 121510062301325) (lf 3391803) (lf 9150449853951027707962)) (node (lf 3288702989) (lf 991329) (lf 1116987274648551468) (lf 128656283140202))) (node (node (node (lf 112711552966797) (lf 6272586616372495335436) (lf 112711552966797) (lf 112711552966797)) (lf 1116998273120780468) (lf 136904835915977) (lf 864776897878818844)) (node (lf 2214780949) (lf 117111478853827) (lf 1810621) (lf 7822338320538517733428)) (node (lf 12148056227) (lf 14966972619) (lf 3211601) (lf 9150566947541339553850)) (node (lf 11879702695) (lf 15101305045) (lf 105562176782400) (lf 1035940071998275660))))) (node (node (node (node (node (lf 1138821) (lf 8265123246295321624660) (lf 1138821) (lf 1138821)) (lf 16040452267) (lf 14832738461) (lf 13422878820)) (node (node (lf 1187979) (lf 882806691430170636) (lf 1187979) (lf 1187979)) (lf 105015911276715) (lf 1925227) (lf 109961632677916)) (node (lf 188425) (lf 918844288368394372) (lf 17181819102) (lf 954862083760619572)) (node (lf 810742502000967812) (lf 1712209) (lf 3391829) (lf 1116994970223149114))) (node (node (node (lf 4630585349) (lf 1117009263874408532) (lf 4630585349) (lf 4630585349)) (lf 1466419) (lf 1827023) (lf 1053962168901124186)) (node (node (lf 3288473613) (lf 828753600833699860) (lf 3288473613) (lf 3288473613)) (lf 12685058205) (lf 827469) (lf 1035913683719208988)) (node (lf 1286173) (lf 128106595147913) (lf 3227913) (lf 837769593765707830)) (node (lf 15637880997) (lf 14698586323) (lf 3375481) (lf 1008911877164236864))) (node (node (node (lf 581639) (lf 1053965465624068192) (lf 581639) (lf 581639)) (lf 101716973740181) (lf 15504007363) (lf 128651921064042)) (node (node (lf 12013707411) (lf 828755801064947750) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 62129454063665) (lf 954857686519414828)) (node (lf 2214846491) (lf 8634004080183119200394) (lf 3162407) (lf 981884781841825846)) (node (lf 129205167038635) (lf 1098999269653250196) (lf 85770967580700) (lf 119860190117978))) (node (node (node (lf 1663115) (lf 1044909887320227848) (lf 1663115) (lf 1663115)) (lf 855785096552530070) (lf 131407143526599) (lf 6863008536317934354460)) (node (node (lf 117110136348821) (lf 1044946176573243466) (lf 117110136348821) (lf 117110136348821)) (lf 14161584323) (lf 8121147447) (lf 819754095744565300)) (node (lf 11476967587) (lf 990906280989720716) (lf 3408193) (lf 109963645943866)) (node (lf 792728653582860428) (lf 122610245066955) (lf 98965107114036) (lf 981896875664425036)))) (node (node (node (node (lf 1204359) (lf 1008922871475208276) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 15101321435) (lf 136352864723064)) (node (node (lf 1695889) (lf 675621310113693716) (lf 1695889) (lf 1695889)) (lf 855787295844221098) (lf 130857656139978) (lf 8043735265026314502172)) (node (lf 270345) (lf 13490512067) (lf 15973728446) (lf 9150566944242804670516)) (node (lf 12282355879) (lf 123709085573325) (lf 3490139) (lf 1116994970223247418))) (node (node (node (lf 9463472261) (lf 1008926170815397978) (lf 9463472261) (lf 9463472261)) (lf 12282405043) (lf 6510338081) (lf 123154362925152)) (node (node (lf 3288604689) (lf 1071939182068498454) (lf 3288604689) (lf 3288604689)) (lf 35738356244535) (lf 13503521126143398363182) (lf 810742498443296812)) (node (lf 18143888187405) (lf 1044945627757707400) (lf 3260687) (lf 1053952276182155318)) (node (lf 828759099600830600) (lf 1728707) (lf 3473785) (lf 1116998268758032448))) (node (node (node (lf 1630343) (lf 1117021358502264932) (lf 1630343) (lf 1630343)) (lf 9002839869819446395028) (lf 1053968771877191842) (lf 136348770959472)) (node (node (lf 12013756563) (lf 891813892429758502) (lf 12013756563) (lf 12013756563)) (lf 869299194305118384) (lf 1666396739890462770) (lf 1008900881242652716)) (node (lf 10671579287) (lf 44535388921869) (lf 3391797) (lf 1053942375477182518)) (node (lf 8633913991695749628042) (lf 14899888278) (lf 109962706640940) (lf 1117015866312949856))) (node (node (node (lf 81000834017453136398098442) (lf 5682263784414951669772) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 106115288719541) (lf 1071984270166769830) (lf 9150404801462079504412)) (node (lf 954862087519248530) (lf 15235342531) (lf 1153058410180968632) (lf 8265006135112823734324)) (node (lf 12013887651) (lf 7449747535) (lf 3547567) (lf 918836586081779770)) (node (lf 3288719403) (lf 999920078253801626) (lf 1035927978913873974) (lf 1008918473428697164)))) (node (node (node (node (lf 1335435) (lf 1035944469373681748) (lf 1335435) (lf 1335435)) (lf 11216124826914795126800) (lf 15101321375) (lf 112159246647372)) (node (node (lf 1302663) (lf 6272586620770541846548) (lf 1302663) (lf 1302663)) (lf 12953559227) (lf 1071985919098699946) (lf 954848890426392604)) (node (lf 102815008792731) (lf 15503794375) (lf 17249018081) (lf 1053941275965554740)) (node (lf 12416508069) (lf 123709085524113) (lf 3490145) (lf 918839883811356736))) (node (node (node (lf 10000375941) (lf 1035947768579670106) (lf 10000375941) (lf 10000375941)) (lf 12550856883) (lf 1153045214564942032) (lf 128652189450340)) (node (node (lf 11879456909) (lf 792718200034033690) (lf 11879456909) (lf 11879456909)) (lf 12953575583) (lf 16040943823) (lf 9150449846254446313516)) (node (lf 1279039888305586188) (lf 120410416455883) (lf 3326235) (lf 918834387058524214)) (node (lf 1044936280432214152) (lf 1744981) (lf 3416479) (lf 112163608723532))) (node (node (node (lf 900799099506311300) (lf 134702523793446) (lf 900799099506311300) (lf 900799099506311300)) (lf 11437512784544503578662) (lf 6778560549) (lf 900818891990007836)) (node (node (lf 5704491029) (lf 1044936279760633894) (lf 5704491029) (lf 5704491029)) (lf 1153027620231119024) (lf 1859795) (lf 94565517000748)) (node (lf 14966579351) (lf 5436448781) (lf 3359031) (lf 1053942375879884854)) (node (lf 3020251149) (lf 8120967253) (lf 1008900883859898412) (lf 136352864600164))) (node (node (node (lf 112711552868493) (lf 7010429357724455305228) (lf 112711552868493) (lf 112711552868493)) (lf 12953526453) (lf 66527500755045) (lf 9150422815860589019164)) (node (lf 12282159251) (lf 1613893) (lf 2105533) (lf 1008916279774150708)) (node (lf 55528894275619) (lf 14966989007) (lf 3342663) (lf 954865383100809274)) (node (lf 4228243499) (lf 14832853205) (lf 1008908580441292858) (lf 1053954470105088076)))) (node (node (node (node (lf 1597603) (lf 1035944470044786772) (lf 1597603) (lf 1597603)) (lf 12953460909) (lf 1827035) (lf 116557293158484)) (node (node (lf 7600842271574581133446) (lf 765693303332274196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12953559221) (lf 876589) (lf 9150593952646429409308)) (node (lf 6862900449933387776138) (lf 128106595147973) (lf 3449251) (lf 1053941276368257076)) (node (lf 12416589989) (lf 1008921229187940496) (lf 3309935) (lf 954868681635692608))) (node (node (node (lf 13221666949) (lf 1053965465221365856) (lf 13221666949) (lf 13221666949)) (lf 12550824083) (lf 140752589668560) (lf 136348770959460)) (node (node (lf 14027202705) (lf 909818389160312864) (lf 14027202705) (lf 14027202705)) (lf 12819292335) (lf 1076488969238724782) (lf 918828889500385324)) (node (lf 990895282651873428) (lf 129206509461699) (lf 3490077) (lf 8634031089679745056822)) (node (lf 102816082665643) (lf 1098999269653364932) (lf 954848891969896476) (lf 116561655234644))) (node (node (node (lf 614411) (lf 675614713043927048) (lf 614411) (lf 614411)) (lf 105015777091735) (lf 61029942616103) (lf 8264952078723155656732)) (node (node (lf 117108525670547) (lf 936856486981271620) (lf 117108525670547) (lf 117108525670547)) (lf 5033730115) (lf 2040053) (lf 9150638997438796218412)) (node (lf 53330676293661) (lf 990906280989769924) (lf 3440955) (lf 954873084648259642)) (node (lf 3020201997) (lf 1794139) (lf 1116987274916986924) (lf 136352864600176))) (node (node (node (lf 7526974222789667537028) (lf 747674506507845644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 34638576050203) (lf 16712016103) (lf 9150449837458353291292)) (node (lf 1543675913) (lf 117111747289283) (lf 140753864720572) (lf 918833286741590068)) (node (lf 12148121765) (lf 16040714443) (lf 3244369) (lf 1008908577824047162)) (node (lf 12819243183) (lf 15101305037) (lf 105562176880704) (lf 9150621000632472748108))))))
set_option maxRecDepth 524288 in
private def p15831 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18403288a2939f12943274629894a18a245ac4a5095218ea43ec06100ca018c43e88b5025e225a4e6c1bb1169170e25485c29397128c25086108c4f044c31349c580ce018c4e248a3843e07a231bc6370942126c32446378c6e126431d488382fe07aa43bc877114604b4441497f89c625fa4e4c41508750cd60338063075a0fc212cc4e7045a090c19a8258938f018403184010281267e150899e90ef04a40958876938b0eb420f83f283bf24bc0ef8244938705bc0b884dc93830d1c1a489bf87f22652019c03300ad26f623d87d8937711e423b87d4936b012c4da49b9935e027c0318294936f10042da49b5809e0f4a4d9c3830a0d26c601e80f0935f0194102809e935b010401049ab8a26141a4d4c44709b9269e11182a100ee07a24c7c37b131d269611782a70499268e0a8828b040a0b0a2b4c9170ad12686203807d0289267e10f82d8933b05fc125499b8a3213fa4ccc3fd09fd265e1fe83be932b0eb41f640f5818a047a077c0f5001203ba4c9c3a70ac926461d383be931f0bac18d498d80fa07b24c5c0b9010126261fb83a70781261e1188294930b0e9c1e24983874a0f0a4c0c3a5078125fe14f84fe849f08bc127497d8abe245c49b497b838e24324bcc3f9067a0faa4bbc29b09fd25d649d82c892e7039c12849718a9614e24b7c1c7092125b60e3828e850b08ac142496b82ce07324b4c21f05a1259e0af813292cb01840a0496387f20fc24b0c445091d257e200814492bb00bc03f441d883a256e1d683ea887f053c065811e887310fc27a843892b3033c118811e81a3047c09180d107d50b5e22682d685df101427f42ed85de0bb426e4957854e092a4aac0f1080a05024a9c3a5077d2546117824a929f0db42b7494d8096055404f494b8a261054285415782ae03ea4a4c5150a11251e20184fe8b6705642d9494381da03d4063824a920f111424a4901874a15922dcc433071516de16e830c8b67083448045ad86aa01aa1aec403078104e605c813906ba01fa2d1c01f060d151e28184fe808b151c022459f82ca15322cec2c3041a141a2ccc155042f030c07d411583de085c08a459785d20b9c26e45958a2223fa2abc513082a141a19ac5570a9906f6027890680a3010c028406d80b201b208ac05d0379016e02d8114861b011c186405f80be0cd2035c05900d501be02c806e8ab316b42ac453b8b6e14ea2b7c5b3128515b62b7856c8aab15bc2aa45418ade15022c7c5990b2d16162cc858e8a7f166429f41658b7205922b1c5630b09164e2ca859e8a8b16742c944cf8b3a15120b2c5a3099d01160228164873f01941cf434580ce0d12041c061010502060308080849f138c127425189c609421a3c067068d064e0268192839f01940e741cb80ca072a0e6c065039913b626f84ec878313841e0431b809e0c6a07dc04b01f5015e024805680ff018403f43c789c20f1a1e1c4e107850efe27083be878b13841e2424d89c60932129c4e304a5092e271824a89df137c27744f389be13ca477c06311dd04860318120823f018c08f490589c624120b6c04d02d916d628984fe85af112c010413d898e1e5209dc13d09fa04ea167c2d709ee0b3a299c5b30a6514be18b83d0810b14bc0424377817e0ddc04f41f5843a027a0b2c1f502c915e62da85788693019c1a44945809a07f404f45318a620212296c0850a5a16cc292805091fb10c447e49438a5a02124a0c16703d124fe061825e8aef158c2bb48fd810a0e3447e852c8abb16dc2ae493d8b0a158c295493b8b5615a249cc0d501b21a52492c31707a9156e492855a8b5716b42d545878b6e161a49bc22b048524c60ca82648b4b08ac120425f8096055412f80fa8a4f1694293454b8b72156a2a4c93109d5085e2a4854b042d24ce115854f926613aa28ec51d02ea153c12045298b6a14a2481c0a703b2085a2bac5a50ae91686294854b8b6a152a29ac59d0a69151e2d085468ae316cc2b8412380c6048a2d0c5b30a49062e0338902824b018c092416582ca062a092c0cb0249148629085a092431264370458b80c604922b2c4e10602100c1df45239242156a278c4e109e111f626f847d09d913362b285230ab6162c14184cd07c524d608981309267090c498c5a9125f16dc2a7451f8b56147c2b482c6925b083c163492b899a090a0b4c169004124a61d183e2924f058416449258a4615962b282c88aaf16e42ab492382be0b222a8c5510592147c2b449218b72153248fc229048524762dc858a9237245426e49198a7a245e2d68550922b006c00e844e91eb134447a439f840a072a1ccc399011e0e7a489c291052a01940b3820503990dd617583749223019c1bd82eb06911ffe06180ea8feb1fd43fec7fd08ea11ec3ff47fd900a11dc3fe47f58ff61fe423c87f4921f1dac3b8847b0edd243614d829492171454484c2a109fd241e18d846388c61372482c2990462092a0b5c095013200820b4c16902d61372481c37d069124061c2809e8ebb135c1e745918b66164235bc6b705361d7247fc4df09e123f62d9857a86eb019c1bd8344863b0dd4027831d05c60c6a192c04906ea0c9418d48fb89a623e620382a909fd23de26988f5854623ce20384fe8b3716dc2cd48f1832209a21c8c391072e027a477c0d1024123b61d483ab004123ae11682af050105b60b682030325) (q (ReplayFast.packedGroup 6 0x8fc010492b80c601840a1434986920d92490c92b07c51b7636e849f1241264611b82b9052121362b382cc8dbf0fdc4c846dd90aa129436f46d58dba128425286d48dbb213425486dc946303ec1ea4a2f88921372516c295052208140e64a2b846e27ba49dc15f127528a626f823709b9147e28f84ea944f0f5c3a4492d855a24b2277c27509dd286e2728a1a82f305e4512c2290481288e24d869292cf127424d87e28a83083c0f242cb832211b2034c5410ada057c14d890d051e04441568967059601a410781e88fe320fc25387f09443127424d87ee943f127424d87fa943b06dc4ae81ec943711dc2754a198572142a50bc92b0771285619580350661284e24d870686e724dc12182290e490d261a4837306cd27e60ae867a93370a844cd464793f2191a504c09b013a2822508c1110509283e1d78020941b0ae42874a0b8a2a141a504c1cf003e0d22412c4991049281e1eb87cc940b135c1e64a03829e032c09049d38562274a500c3b109b927fe2b482cc92770b3449d84ea93fb126c388499b89be266a4fdc4990f3d27e624d849910a127de1eb87d68bcb179425085e693eb057c098446f890211ba4f9c08d0116073c00d811e93e308840f6471f8932126c40d464790aa128442746358c6a126424d86388c6b18d425086468e2f1c7c38b84990e311c7e250849b0e3d17d620085f493830dfc4e041d9805607622e1c3f90b8527be27085d6937b11dc4de45ad815216b202fc36900bd27b60a989a0814b00a4052489b880e226a4f4c51513d1279e11889e693d7144427648ff8a2e23fa09cc037027113ce23f84f293d30acc28449e785320a3a4f2c4d908d9278e1bf8207091a12fa4ddc3ad083e0f32400c41f13291fde289850a8c2b185440084a309421fda400c615109a129c400461589321852430c3fd078103fe07f886101fe041443247db88ea11ec3ed47d18fae26ec3e849e188660e324aec0b512b9277e01880c301d927761d383ec88cb054c07a42df8892008202fc2df069a017a1c1c4650705270624689c093b7112c19d848e93b3003417282f3045e21ca4ebc1c703c9273e28a82d2938f101c0a249b588060f124d0c3e90241263e2898440814b04bc052806a878f100c1e341d983b201b2484c51b087523ce2588960916f139c45ac549123d18be20a89b48c5b18b431748b389ae0f4244fc4031301227619e848e913701f41b3489985c2017a44ac551126d224e13a84f28c5b128431646078942181a2b8c60709421832292c5250ae20c322cfc59f04812206027804b074a0f4243ec27b0b2921ee082886081ff03fc0818109112503fe45080ff115521e615489a090ef0264044839c84d7013402582b304d521d626b84db02e521ce07880eb080a0efa017c02f016a015a438c16b06350e0e1c1831a90df12cc22284688fb30b941a24649853a23ca179c3af05e61372314c3f9066e1072310c49d0e6d17ae4a58557041a139431484e70c4217ac160841509ca1904321843907221f62314c94b09ce13942ab86210bd60b0410684150962191c324843907221f72310c5e107fe185624e849b0ff117de289843a8beb0aa40a0895f018a162a2f5c75509621d5a2f1c37f09120bcc1a345e18a2627222dfc5bf01aa036434945bf8cc2035c38345bd8bc216f406c85be8bc3035c06a85e08bb30a5c27f45d7874a13722eac51b1211174613a88fe887b100421e45cb8566274a2e2c3ad07d6263c1ea45c3867a0d922ddc2a900fa07a228cc06700ca241a0f3c00700c2019410f817f03cd06ee0bf8252800f001c0dd8335939e177a184c29f049509fe033806307f60fba0ddc519002e23fa07ec393088100662038362800f22d400b81bb0baa09fc2dd8061002a001c03183d70bae146c07e8019053e172c07980db1142226c09588748033175c1ff801884ff074c1eb85d68377173c13f83a50aca174207ec27f0ba1005e13d85eb002e274407e83db0ba903f613b80fd03760f7409685d68033019c0308019000e09fc27f85d109c20d941b18393061109fe25385d883ab08a406a824283770054003827701d5005e13d85eb002e06ea0e9c2a3138d06ee00a800704ee03f407583dd0bee0f6c2fa812d87fa260200bc277002e03f61518954802f170c00a800704ee03ac4eb806100c604b407e82770376044c19a85e30226005400380eb03a2018400b80d5030e18840bc889d025621c20ddc015000e03ac09681bb13ae019c030806500c6074c13f85c5022621dc24984950a0a135c1f9862883a7005400380eb025a018403180fd8c2a074c43c80fd10f5074e0e981d5025e22dc0cf88b28c2b0184031886f03a6075444c819f112917162e283f909561852313c1bb025b019443e8627025604b444f462790fa01840328873025222022e2c6270b8917ae2fd85eb13b2172408989c50c552766151827712a916262aa858892ab018400a800700c625522f5c061002a001c03185eb0b920a8c13b895592aa04ea4eac06100ca07a244bc06100ca07aa2f5c9d513b2049c0308015000e0194031827701d617ac06a886f112a075444b49d9824e018400a800700ca018c0cf827701d617ac06a886f1132074c44b49d58bbe018403289d50bbe0a840308065033e07a24ebc091002a03ea4eac21f03cd274e28a850a91070a9444149d18542) (ReplayFast.packedGroup 6 0x41c455410d820e0434087888e8d870a6c44146c18f4219fc06d86f28d57129c36046538d861b22328c6ab0ca6036432846ab81aa035c355411987f60462495c36b13c1243601b80f2910724340a8828e8c9f033c08f463f82be24d22cfc4e70b3d18de07382a7080a24aa319c6370c9e18fc31d84790c6518fe31f864e8c87018403288828c3b0f6c30e463f88ee11ec3214619854e25942038619094e18fa563c4f509ee25920f3c98703cd18de28c86368c9f2b1c32740938126228a327c63f0942193a049c2b1043e001a048c0930122001c161457780ce019424a41498aee0522590c4f509d9228e03080651642001c15088a2964301940318b20802f01940318273002e2c8614b8292930f01940318299130d2bde2228af6963f0eb41f94b1d853607840ff829502a2027a588c2a916212c6e0e3829b03b22c660f580b700fd2c5e152817f03c92c5620f850696270ce424744d189a20b2e18b82ca86270c4c1e8454989ce15245124b1184360b5257ecafd0e352c3e3df84a10f792c365848b0b8fde128c4204b09894e12843f94b0789421c1a582c8130942203a581c417087525d6273897493ef1f244fb87bc904312843ef4475903a209c23a8820909712844254b0188f211ec40b4aff903611dc40f4a7389a629ca57ec4a10e412bee222849093cf079449689e68a830abc47582c703721502177c4e105520bba4b4ca750041258e28a82a1056625a2232c96308ca0faa57cc445062e12c4240846895ef12c42344af588fe27aa2d1c00b0b45020e01b808295e7034c4c04a9195220082578c4290a1511ae258846a95df0eb42a84aed8862058a055c043015607bc04246a188f61a824ffc4e113fd2bae1fa840102412afe2028abe8fff0e944c083bf007e1ffa574c12d07fa2b9e01f83be93db071c149828f09b2033c4f6849495cb031406483ec948b10141e2495184e22542298ca45088e0082051c0a300a105260a480b10a61294e52984be95c7081c0e74ae18a2a287c285487b821e21ea56fc2a302812b764e181ca81a3054414580d095b70df43ec46b9894a128435c4ad780122b5a56cc22d05052b5e00e830695ab00c40784ad3907a205c1eb884a94930b945244ad1805e06ba567c33d12c52b361fa841307d92a8620a8aa108712b2e56386c10d7e11ec35e4ac98082061a563c47313d52b1614c8250888f111c18c846c9587141c20f8ac186fa0d12369c4db079d1b2636483d90da51b0e1ee83db0d852afe47683be95730a7c55c4abd86860faa55dc3b107a12ae61378950956f1e941eb879a8a5b010c29645b786d616da101c0650406027a170c37105c20c32556caad0acd27761fb89dc956b145415184e105dd2ace1568a3e84d709cc13548938906224a558c44512dd246648c8130955f17b425085f0868f12341a34aad8aba2a9a555c61f0942186a554c0db123d2a9e1158282954b128431e4a8988060efa539c04f00960f420b2c22b02c927fe1fb84fe84af08b4157825692db0a6c4b649d780fa29ca188c481062110f628d843c83b30a6c4eb40a7814e076208ec3fb0239276614c8a88909b0bc44ec41df93fe24da0eec1dd03be213210dc2230436027a551c47f09d92676152899c9543144c4a585570bc20adc15a837909fa027c05f82d8953f036c49b4a9d854a13fa54dc9350eaf246449b474f8eae12843a7497592ea13aa39ac73509461d5a19bc33707d526662898998943f0adc15a809e90ab0ff42f04803943e2154251880292cb018c4b24a9981ee22ca54bc0f707a22a0c1e74a9581ee09a2549c267032e09b2548ca3d14010fc61fd83f094e30664136495f89b2099a20ec2a312bd0fc653883f1083a054c04f4a8f8192050a4d8c145028203144d84a8d807e03c251bc021023628da3f0c3dd0fc1103e207843a950b019c5424a6f854e046c06e8142823b04745374a8b875a13722d6c02d0b592a26118824c8197053c06580fa950f05442c54a8585ca00822a8c2f1068909062a8824095070e0418d411982320fb2438c2e310e12a0606e802094ff08cc11a8020947b08e451e4a7d813a0c6a51ec23b00411eee1ed83dd0f751f0651e87c094f70ec411d84dc94f31014476802101be0f0200cc07d003129de07c83d494eb031c06484dc94e7101c1b24a7187f60faa2fac09f00e617d2537c3b507d90c2e00280130092013c185832c8317264c0c5471d87a2055c1e6435f88ee11ec38e418b88020c041c9856507520d7c0c5843894db146c4bf4a6b94ba092a534c2b1129523fe13c88fe94cf0a7415e81170521299625485dc871f0e541c7809e94c710141e04a6189ba0b7e22382de948b11245224a5f85fe0f1252ec17d03060082188c191088e0c4423649a9875e26a252dc2ed07a9296649e838a94af24744944a4b884e141a2c4c58907711516525854c85f30be43db440b810a1514205459f8452167a52ac0d904851b562028952893f1b5424c849f09361b5a2b4c9270ad2090a529c3850a15294624189ea949f120c27642f5875e0c3c17a4a4d875e1372525c91d07c529261be8346948f0c5c1984a45831a11b2521c31708d129061f18a3f8812142a39ec4e709ca1cf251ec3d90f9d28ee41883a3102920b624c882c947328cc14749138236244a51bc291052601945194a3580c601941494a33847a))) (q (q (ReplayFast.packedGroup 6 0x1da428489010962200a0efc55b1392035c59284c306a613140af81df06a62c944e480d70986156c26284ef8eae18fa262c4ef106110d648f852315b10ee62ad89c901ae2c942618353053610d43c1877d0ef20ee42b384c487730e8c4978587048a0ee422b8786898b057c14d84f705920ab4284878f096212643c6443589ee24dc2a68553123a152c29f8657022620c40af81df926e24bc2b385530b1e13dc0ef82c9055a142c41d8409098a10d232bcaa713ea0ab44188a3b1481156e4e480d705522c942618353054a0a6c27e84f701a6036c2aa815f16821b8c59f8aad055a142441384b1104915564c0881489df24dc2a9853f02b624d223ec7ff079d0f96157855b15b10f8e11588070e720abc2b443538552035c1f184f709de13dc15282a901ae0d4c332847d0cad0d4e27b82a105360aa44e480d707ca13f41a984c30cee19bc11582af07b215a45798698898713dc55143e595461a7a1f1c6a509421aa21a9caa30cfd0a0e17189b30635035e1ee80d685031e4c250879481af130c374822b01ae272459282a909ee0a0434e87c91052044c49b854d0aa624742a5853f050604d4156850b08120f8c1f283a306a6203c48087ee8503128426186e901ae272449b85550b62286c42284c301ae1ba449b854d0a96126c25089c904560a0442345a1814e168448146e9853627241ee865f8f0212843bf465b85c62a0a32cc9010c2916ae3b5878489971c4c250871089870a944e4829b09860f7437444c38cb2272459282a50542035c27b83dd0dde1c2c0ad8113126a14f429c853f0b5624742b582c9059a0ab4285840907c6132c27584c30e2519664e482a50552197c1eb86570cb6240432c40d7854a0aa44e48b4316820f7406b4b4b8942198a06bc0d70e092d2625086e6968f28f4010844d13dd198624e86fe8cb3198425386588f371e6c250879e968b1cec2508740968703544e482a909fa034c4c080d907ba1a42140c4f7096214241408afa955b2ab41644b4189fa2bca12cc37f068908b6157822d04b2090c4978567020a0b22371c6ed0dc619da42cc10510b12cfe089880d01b61c3a3c5c78b093a1dba59dc78709361e3259bc76f094e1e123b5c4a109461daa59ac4a30f590b46168854e91672a0c45947918226036c59f475b949e1e42391ca4f0eb515160898545126d1b8e06d87788ccf1b8c33380db0e45167620a859c932f05ec0c0802092430e944cb4131826214f429c8917123a24824e4c4fd09ee272248cc93702b62462360c9170d8224dc3794ad9855e2b6221fc4fd09ee107c400850b087e2cda48dc64f1236047a599c4a10e011f861ed87e0962b096c1e844fb89421264599443f875a13f427d84f7083e2c54400850b166a0afc1f5837f087e122459d83d4967f1d5c5624b3d8eee19d406d86ea95d30eb420f8ae88ce71dd455486729677119c25f4b3980f603aa59bc1510a4907e63ff83d083ef07e40fb88c695d32ba44ca4b35875a107c400850b09ba05443274b25883e2c92599c83f109e0f5c40c4b25875a13f4154829b09f6265421f875d0da61372574c43f079d26ce21389b2925702c449544d1890213424f6c29b13d902ae02e80aa913318dc4aa437186e22262507c0bf141d297e28d8b24872f0e5c21c4a378806297a4b1c27312c511ae222846a8147008c0514203809a080a0a7c3a515d104960a78124873f0a7451b40fd87fe03f2143c239145d05a601e8168840b012c0328167018600f40108205073e25ac143887a9663039406f82de965f100c4bb4b2d84e6273a595c16715c52ca61ff85b4964f10042204b25880210ea591c3ff12ed2b1606d8130941f0de41ce467d8cf6128433e4421884612dc50543f187e20d0404f8119884204624ddc3d101861c724dac9bb162a0e0c36f41c9839205ca081c8bb1162040c43542098412064a4b8c11302b60abc49a897115b109be159826e85030ab41404951883e0eb44bc49319346135c56742f985f21efa232c33d08c920b625d85069057002c00d80ec89df11fc27745d98a361762292c59d0a150146028836b0a491fae0a08037027d1fa60648a0e8e8b0314090407f806e01fa312c1c7053607aa0c2c0e30309188e1528a7f04a10c1618289b485a30b443118828850306e414042d185a2155a311c4a1158911be18b8437832211ba1cac2a502fe2542168cac5072a10dc416426f853e08bc55c826f12620b420c2c18512f910de2f083ff0932128c3f5439589ca139c25884b9096e189441b87451056188c20a851312960b0404f839509461fa41ff8436872b13941ca84a30fd12b162f5882e94ef10a453b4a9d803a003407540d781ae036432f47038e06035c06c86628e071a5c06a87088cbb197434780d50e05197606b80d90cb91fb63f684a710652786222848490f7112c52646c990f61b224dec4e315390f1e18083c692e70a9c4b949ad838e12524d1c33d0929253e15182d48277054409d47db8162253a3e8c7d1137a1f6c3ef497d84622b1247ec02700a10e0e17183829157282c4d1488f891a2b8a441c14b110514b64e181ce815b02b4296488386da23f22cbc597135900960128051815a01422c9c0b3098e0e322c1c5930b051f064be8aa687070c7c1c146518f761f022dfc5bf0ca121961d283ce8f430f6c1ee880e8b7f12a42df46c990ca) (ReplayFast.packedGroup 6 0xb9c17883648093001414e839f00420a2c547401385fe2a22008c28b0245003e00280e31501001617b800504f61612002c005094a12a431c4005800a0bdc10f85dd07b622042e94005800a179c00980970c5e0224539804f00920cbc02681b301320e6c008835b0be22b22002c005012e012c31782f701320224027800f07361c7428a88f6809709ac17b40058b8e11cc00982f7009a01240028175110216f40d785cd04e6061c2f2804902ea01340d782f704e613ac2d4892f123e2aba002c8810026001400780f30096012407f81a70b7a2174083889081ff001400780f301fd004e0098097013202240bc887712020e6a0bcc2f704ee160c2b3830b0c59025e198817900270bdc14f84e30132025c00982770b060b6422c85db049a276426d84d912b22b3428e83450ab1147617b83ff14d9116617b851b07fa25fa198c4590b8d0c2e1eb8aaa830f139c27284810bdd05e62f28179030e0bdc4b18aae830f0bdc0c382730ad1061e0268049000a00440c381ae82f3171c2f385c10092013c19684e7066216a4497822906160c040bc851d0c7905e611485ed02f20f6c2e9430b91020c2a2f8c90b05ed17b652a861a8b83139c19885a9125e07542e04331809e012427584730661179e44085e68bb70bdc00780050bb5179e2e6860e8bb70b6407645cd87b6180a07fc04b009203fa16cc51b05460b622cdc0d50a9d163e27089988b070bdc0268049043e163a2b8c3f7130915a62f684a90b990bde17b85690ae2181c17b85690ae2120431845718c1a120432045698ad20bdc320860b0092013c19889eb0ae20e4c30945718c8a11661ee862c85ef11644f582f70b8d116617b85c7090615c217bc2f711020f6c30d42f78b0a013c0248a1b0b5216c42ae856d09420bdc22c82710c1a17c419781ad034e160c25486350bb6076415285410bf10bde2538a1b0b6215b42d48587125e166c17b860d0bce193430b83010c3d193606c8a168b3718342c284e904fa013c024832d0c2e0e4c326445988ee110c50d85a90b36128417b8459095205d42d8856d0b5215742c2858304e217c431a85db054a15042fc81c713cd1936027804d009618b41e884db04da0ab449385828c63128431846138946184a31ec2a9131917fe28980fc8b8f2a9432645c18b8e12842e045fd8a2614222c7c17f035d1636156894a8b0b012c02486c88b0717fc25085fc8ad3013423586348acf299431e45618dae12ac3fc455b943e273a2acc6150aab123c24a820715b9095e2ac82568aa30dec57744af81ae07b21f3c3e706fa15421b4c38d0b060dbc0f984c1095d01b61b4834f071624f403643c591da0f1229cca4d1521148e24c884e8a2f13741d9c3b5076600821c6c36f09820e32207c3f50a2e103a1bfc9ad06fe25ba277c44d038a12420f4c29b038e07a20ddc2a503750d1e1bf834685130544144864e89db13844a344cd91661d72262c049006225a2261c6d909421b82217c0bf07390ee628a82b1129d0ede13889a486a7136c1d483ab14ba25ca18fc07d06910b2616487fb09561b62164c4a90d5507e625484a71595077e1d580ea81af077c15480d703f21aa406b81df055207e425086a483f3272406b8b2503be0d4c18f829b03f21e0c27e82c9098a034c2aa42c99062044c27b83b701b62a7c2a68553123a152c29f865683f32c940ef80d703f220d406b8b2503be0ee40fcc1f90226077c06b829b0f0e12843c741f9863e07e41a9815f01ae2c940ef829b09ee2b1429e85390a7e245c48e856b05920ab42178a3f125110be54f877c83f30d4c06b8b2503be0c7c14d81f9101a11f43bc43e395e613ba0fcc31f03f20d4c06b8b2503be11f441a83b9894220ea0fcc29b03be035c3b489010f0e129c3b841df86a60c7c0ef82a9054a0a6c27e84f703f20ee41f1842f09ee293c1ec875f08fb0354277442f87720aa427b84fd054a077c0fc8a4f07b21a021f1c35307722c9415484f709fa0a6c15281df03f20c7c1f1867104561a3c077816101b215a445082af04ea19a21f1c4f709fa0a6c15282a903be07e41a9831f13922c94217877309ee174432e83e2885f0c7c06d83b906a6057c27b84fd05360a9415481df03f22c9452780ef0ec208ac2b488a1055e09d439543b9964a272415484f705360d4c18f83b9149e1f0a1dcc4f70772293c3b143b989ee0ee427684830d050ee608980d512310d4e4e482a106a61e9425087a686a72c9415080d709ee0d4c3ad87a286a7035c15083530f660a8406b83b906a70d4c27b84fd054a0aa40ef81f905421e6a1a9c2a105520c7c14d84f706a613b4391842f090619e2217c1130f222a7c2178a570a990d4e15080d703a21adc18f82a90cfe044c1db82a50a462a9c15684f7147e24a4360858c863f13dc27e82a50552077c1a981f913920c7a0fcc1f909d90f9608983e4863f13dc276848309861bda0fcc3a51302254c0fc847d153a0c7c541447d874a11f2261c3d90de90d4e06b82a515f9077e15284f703be0d4c204855b0a0d0d4e15280d709860a6c0ef86ed06a62c94387811305421bcc4e4871502be133427b82ad0a12156e25887168a47158429f8585158a10bc49441df8542035c26181df0f660ee625087ae83bf130c06b829b03be0ee44e487830ab613dc2918243044e27bc2228b3a8a4724bc2b38927055a)) (q (ReplayFast.packedGroup 6 0x13840b446498832027a322c21b05420b5201cc039007a05122e2c41f07ee171231cc3b1152d18d620f895a8c630f6c40f462f87b60f7440940c981922a322eec84507ae207a1dbc00f076d15a648a8a7485830b0420d850a89af240451044d1922a29ea237c2fd0ad10f561d283d481031fac0408ade82330eb408c43eb85e21372197c4d707d50c5615f809e859703a4317426395ce0f02029c4e904c6014c3e8847708f613a41ed881f120218d2029c0d108e60b2c26b8191062e279423784d10c662a6418a84bd14ee177404f8053142a0cbc05f86308c6f0e844304635894e1ff21adc5cb070a27a2188c3110369098e274863306b6098c3e8894b082a0b0415f82f9087110de23c843684c703441ad8473062e252c20a8a0507a6098c2364631808206ca317c0e1004111062898b0305f21102026c3f5009917b61ed881a886f0f6c40b435b87ba21041ad84368ba70e142e944bb880a18cc23984ba800b037c00244bb859617b44c04311862a0c440c8805300aa15641328269057e253221bc499107d0c5618a84bb086d183e06182688a73156429c45f7894a1b122c1c841094a1b3a259c3d710350d6e239884108f20d6c41e446587ae21021d7c3af0bb910fe1788012881326541d680cb079d0e9e1fe85d486a718dc1a9437b8a36253a19ec0db0a9d0bde1ff89bc850312cc25a809e826312cc437837b12c1034606881310b060a8414042d794a61422068c7d50262034427082d70d720bbe201890a850304c428a80d109da0b5a098c0d102620bbc31a82ef01a21444140813085df0bdc30782ef05ef034409885130c620a0631787d4826304c41404169874a1772098c16901a204c42fb84090ece1f543e686870df611f43e383a707ee262419e846505ed102621f859504ea128420445f785ce10fa204c43f13d614440b480d1136a1912098c43f02d203441fe863905ce19243b386870df61f1c2fb815b01aa044c20481308c9305a421f80d10c72165425082750c8b1d9434287c50e5a056c1f2464187ee2ba221fc43f0c82183e30787de8c8310fc177463987fa013231ac5110c63160c17b829b09d918be27082d7165e1ae2316c2190442027a311c4b10a1d187e213809e86f30de41b0461b8c36187c1a7834d110d187e46e83551111186e44588e506a2237a30bc2b3012216f2309c4271059183615183b48c13162c56f451d8832106c15a851c8beb247c2e7c0d310f10bbe250860c82d30bbc0b485110bea0342177c1690a221f5406882ef0d7105a606881690c12226415484a90b9d183e1ee87cc82d303441d280d10c1e298c07280df080a13841df82f705fe05a4010858313860e6a307c43f0c1b1f5c1ee87c887370aa41cd460b82aa0f52303c4850bf306d42fc81b08c0712fc28745f98176015a09fc0cb027d0d4e20280e706a60f022fac2ef0b050f16415825083eb08940fa4005800a0f122adc0050ab5145e00285168a73001429c45f1800a2d1a0b4c00502d10d4e00283528bdf00144cb45ed800a2cc21f8c00507e1179e00286228bcb00143f442df800a0b7a2eec00514c1165e00285968bb7001458e45d3800a2c420fac00503e917360028ae08b8f001455f4531800a14c22e0c0051471086e002821a8b7b001450f45b3800a2a822c4c005150915a60028a788acf001453f438f800a0e3a2acc0051479147600285f48913001452e4459800a28ca207c005135d0e4600289b886ef00142d94331800a0dda04fc005013d0be600283908043001401042f1800a23b213dc2b91295034658780d10a3a128424480d187660bc413d868701a20cc447f86fb01b61f5428882f9082a286420787310f8e2aa41d1858884f70cc4250851109be034413d86b912ee0ffc3da42f18662144426f80d10c920bdc26f80d10a221924178443f87660b5a1cfc0ff12dd0bde25382f6867b126c25087dc85b3056c06a889481a30b6416b83f901a20cf44cd855905b2034416b833d07f2266c35c433d867a0b6416b83f901a2144426f843f09fd0cf616b80d10a22137c47c855901a2144426f82d711f21ae2068c0d110420cf41cf82d90f7e281c1fc804c873f0cf413d87b6867b1284068c7d70f7a0e7c16c82f10faa144c20983f909321ae43e9833d013225e41f789a311f603443fb42f184f61ed216ccb0f05b2116416b82f10faa15a426f82a116521472178c6b905b2116426f82d705422ca4250848885b32c3c22c82d705e20b642b345598ad21f5216cc2d90a22137c47c85590b7a1e5437d85850d0d16f626f85110ab223e425087930df21a142c2c15b0f2115662ac85678ace160e250856989521aea2b3c6b90fa9156626f82a516521224250851d87b21f32244c3d90f9111661988b0e876b0acc59643318662208416b83310942281c1d9c3ff0bc10e7e1eb87c8873701f40f5435b832211aa198c3db0fad0bc6178876486172bdc1ba88f285ef12843db42f189421d9a173c2790b290b663e284a10f8d0b5e13d87b709421ed213dc4a3094e1f52135c3f9067a268c06883ee830f00141d98abd004102661fa841309ae0fac244809882f303fc26e4123847e08c407540ff800a0b5a079c4b11561026620989aa812f001453540898962141a027c3f9067a25e41f788f7076a047a026c4130bed012e20f83ce8093070c203807d0092) (ReplayFast.packedGroup 6 0x2b640b088ea82ab1acc25287848097107c574804b09ea055429246bb8d8211ec23c87aa8d3f0e94271824701c203a40bc44138ac209ae1d9837c8133104c04c826b0fed1a5625885568d231a441ee82528d230f742c14197834e065c235467f888a290a0b0c1b9022224c20aec15d0cfe058434f41718d1205c40e6ca2d039a1d12344c295051e1d1233fc15d0cfd073604d81cd051d148e25085228cc3212c4294449894212a423b86da886f10dc1ed81b682e711240b9428f851e054414a41c9930e07240074531890214c20e4c4450391197615281ec8b6716cc36c41c9831a0722140c231130e11140bf81d912de071c11086c3050116ce252885085f7160c129c4a909421b42019c1b50bf2094c01942e982fe1c3a0a0c58b02810b7603382eb0c9d081e00f801d05d20bec103817f05ba283c31e44c39632079214fc95d0e9907f63fd84a310a106de57f8826836b06dc0fe81b4840f1254103848e85231284317415d82ba056c3d442778986128c25087fa84df129c250873684a702340c940cb8196166414841e78a2a09bc13b81e70b66094c0bf829f093d0cfe25b833e892f12dc525429f84ee034414f81e704a605f40c1824d02fe125c25284a10d8a0f643674497892e1b1c1ec86d08c1713642ad8566849b138c126875710f50cb63f983d70fc90cae26d81590c1506a619581a90659158631784a10f41156e19d849489af24041be44c3900a129c428443788f610da1bec37d094a128c25086bc86fb158425384a90d7d0c4e41383d910910c2626184a509522142129c277053e094c1848ab903ce0df4068805509b6273c2cc831286fb034413b8309157208cc1be81b7035e120426b437d84ee0c2455c821d053e079c4828233043e072c112855b06fa127a31cc4db1249125e25284a910820f6440d437d89b212dc505837d092d0c4e189855a86470c8c32e40338066015c01882528c43007431c459b8a320eba296c52d079d163e3768250875f111450083af0041163622289ee8a5b027410b43898fbe1ee41c487ce89f70bc41e144d784120b3a126c56704990d96201836488c3041c458445d88ba117c23088e288bb233c22e88d8867f0cfc2474207840e072a076c01d001a03b224ec94304a50936165824c87eb1c7c12941fb8c7a0e6c0fd852c8623064424083108417082c28443c1944e1cea1d5c0d3113d0d4e1fa85b480970eb4025433d84520cf211ec2af15b204a44ba41d5847a070c14a86c30e89062e0c581d507b61cbc39f89010e6907560c5839307b60f740ea83530f3a1a5426b881086a70f740c588550f9624043f841d587ba0f6c0c581d50eb620420eac4e707260e94202835307821c5c06988b48317062c0ea84990d7507560c5872d120218820c5c49f072612740ea83ab07b6062c51184d782b616344ba449d83aa0f6c4fd41d58756163c0ea43ab89f60f7426b80d083ab062c273839307b6166c1d584eb0b5224bc2f083ff093a1a240ea86fc8757166c0c584e7072613ac2d4892f025a034c24d891f0df20eac330459b87ba0f6c0c584e707261d7c348859b0e091d7e1c983dd0ebe100c510459b8452166a0c5c2a90316138c4db818b06a6126c3d0475d89ce13ac2d4892f0eb9062e1c9818b07b6284c1ed84e709d616a449785f512cd062e1c984050ebe062c068475f87ba139c27585a9125e2604069891f13f90b7644d85890031014616e80508ebb2bcc48f45698ad203b23adc4010bc11d5e32e830f0acd187e214861e8e5b126c396474d82da06ba310c4990c4107f60fe81928e7301cc04f418b8316185233dc1e503da05b456846178cf6056c4fc87a48b1f0a942c7438d8562185a059c0b3071916e605885b88e4702c439143bb8a362c9a064c3bb019100460a880108583144c1604731803a21322edc0610bb50fc61d683f08e57052c3ed45b986d616e2391c14b15d9170651a85c08cf719ec0b0869c8e3f00fc4a1471580ee27c21a4c07b007e0d22388c0cb0eb91bd626c86f50acd1c2e0f6870b03d51c3e1cd863d0e1708640e7470989020342376c4db048e1bb237bc199162d0fae18b83a50e390b7e16f83ea8deb0c6423846f3845e09c40c8826909c603dc4d484888ddf136c376ca3704660b2c18285668dd30af415d83908dc70c5c1d289bb13051b864a484270b791076200841d018a2b7a0b9c18d02e51b063d684770f611ae61ed86b88d770f6c3a046b98e3e208a353c3db0e111a8620a84388cdf1a9c23c86a082e7070c0b943938cde0e4c30a83ff131d1a3e28d80fc8cdf034432c866f01a2196434746a78d4e11dc35146b780a61d4423b87548d571d2c1eb87408c6311dc318466f88f6126433743938726185434cc90101a10e4e0688615072613ee27484fb0d1f12cc24d882307ae211a343c7130d0b0f5c38444b3896621021d5c301080615941e3899307520eac59c83488d0708a43934531862e14c20aac1550a151a0621485068cf3139c272874c8cef169451287248ce3027c4a68429079d19be40c83d7107d03d6144815101ea093232bc4050cad19a618182fd0acd195e18b83a513762602327c657030605f4327466582320eb408e8a308cbb136c11a871c8caf0a9c4ab825301c6159a327c2a7001e159c12643d382b205541e9436981660da2326c03d00410f1611983c482d3)))) (q (q (q (ReplayFast.packedGroup 6 0x138c024809b048e26a407082030c320374071800f031a14c432840e181a6006403881e709c60e9407080e901ce28bc09d82de813700640248071013605ac0bf82a504a2136411a816d0c3204fc3288481062e18e452189e5084e10a425e81990e7212ba0b6c1e70092026c038820282d70124038809b0ca61294189409b80e20784323817f054a094400c809b0a321bba0a0c07f03d503b613c84f28197144c2588afb011217f40e0824c813712c4185816d15f5012603881ad0a260bdc184401985ce00641ca81e0803300641188299130e0734271809b080e299c0f0817f030a1c5403e863d073626744be862514de086431681c30092092c30f8a5b02d5026e00c82310532261c0e684e303c205fc38a897d0196026c0a083c501da15a4227807b007e13740f681eb075a08641a4861f09ea0b5c28382bd0722278c1bc4141813624041d285c509ba0754344844f037e0bb430f83d481372544019c1c70d1100660e68033080e0a9c271809b032605fc17487150c8601f431e839b03f6006c00f8219075a187c18f8141013a282425f80190a1e0c741e9419380e21b7404dc1cd00660a9c03884e316520c2420382a712ca05fc03e8207073500ce04d81e1054a0734019899d046606ec0bf8395093a0fd403d803103d606d4242832306c20d9c4f181928067190401941939056079c27a84fd03261a04284849d058607fc01881ae8137073427181b112a20fe431483ad1002107c48d81510136180a0d8c1e709c6078415281cd165209c403881b104070c4c25082028363079c0f082a5039a190c0bf827100e21bb40d8825101a6148c09841e180e20c22019c1bb01a62674152817f072a01c40f3859501d204ec3ab8032839b07842ca81ac806708bc1198485006505c60b885d7105607320c9c1930412082a135c6a50f5e1d4c41a89710f0d080e3d786170405097e40e83d91085093620d82c28497085c49f80c302ae026c04e8602840720d4352878707ca1d4a09fc13f04be1af407d41e184f206b6038827682631aa43c781310f6504ee2e485fb0be618044b8862a82631d644b8883a81eb1244249844b068901c60f384e304d60e540bf82a50316190c09d84b1088a2bec47981c100e2092c0dd80f50e2a2ca44ed8339013e159c03d803f0262290c068413191e60ce42588481073a0d9c27a868081eb09ac152817f00e2092c26d81e7072a062c09d88f3096203cc32181ad08d62bdc098830b05ba28741108945084a188c28380f503c106b6384813a80e309ac0f38395031604ec25884ef088a190c152817f09c601c44ed81ad08d606640f6807b0bce29d401041ad80e209ac0f38395031604ec25884ef0c860a940bf84e3035a06740f6807b0dea166a038c26b03ce0e540c5813b11e612c457d864302fe05b42358af702620c2c175807103321972038c4b109de11142718071048e00dc28b407189622bec15282510bce136c0388203084a188c28388ab03c313d41f6416d91e61114258819d08e20c641ba85511586107c27a862311560fb209dc26b054a05fc14f824b046613640dd813b03ce0e540c5864309c60b1c0b6824d036a00c4262860b12860cec17f81e106c90936135816d043204ec16382a502fe0a7c12584db03760e5438a864309d21214126849d07ea01ec30f83cf0646085c2cc86bd06cd093609d826b054a05fc14f824b046606ec32182ca82db04ec163826b054a05fc14f824b09b606ec1ca81ed0cf609340b6807b06522a244a142c789c609ac0f3839503160a94594817f0c8601f41cd8625040f07144e380e3001e276c19d820713ad0a7e271826b03ce0e540c582a502762ca40bf864303621582107c0210bca030c1e741b18d3e163a09dc26b072a0a940bf813b0496190c10781bb01c608cc14f8757006505b6135839502fe06c40b68b16853f09ac1ca82a5041e13a40bf813b0496190c0dd80e30eae1212126c26b072a05fc3a68b16841f079c135839502fe062c321813b041e0864110829f054a092c11981930ac209ac152817f049608cc0dd81e7072a062c32184e901d20934303429f854a092c26d86b2841f04ec1358395054a05fc0f6829f162d04ee107826b03ce0e540c5864302fe138c09d824701c6037443d80ff001e13740e286f710e904ee107826b072a079c0c582a50c8605fc12884db09b208d4163821904420fc409d81e1092a0dd438e413b828a13d424b862d02762bc2163c26b02fe0a9412884d909b60e540f3818b0c8613a40f68b1700e601e40b681c10bce0cfc04f8429061e06cc1638056861f10a426d8485058f0c3c1e7832b0d7a04fa107c26b03ce0e540c5817f087e083c156cb1b006e1892107c6b50ac21ad421f826b03ce0e540c5817f09d2155c4a58415095a12e415682c3011601fc32e820f08720e1c21b83db0e7a13ac2d785b10a4215b426482c70f3d1ad621f826b03ce0e540c586430d3d10fe21f826b02fe0a9412882350d6a158235ec4f515e11ad64a5841504be1b4a359c5131296125c338443f84d610fc0bf82a504a2136c1e146699082129c3f9443f84d605fc15282510c8619a406842cb81d210fc16542bf86520efa0c7c2bf031e0992348c26913be06ba135c26b0d21160e129858307ae1b14292c4a51035094e250825309520f5c363415582aa128425486b482c3) (ReplayFast.packedGroup 6 0x286c2d485b1125e161c2b6818702e60eac3a0404996921284336872701ba1ca40c580e912a21d1c02485eb08fa1d2a024c66d009203a42a780d301b6227c5a24173848609141138175031d05b6250866c81bb03741c9847301d205cc15080d10d1e1454276816d032711dc23d85dc82e70374239839301a211240b6c4b10cfd05464a8839281bb003c24d80dd09c2054417780e881bb05440b680dd0e9e139c49c88b481bb14540b981930942037427386aa81bb128406e4193894217ac06ec70301b905ce158817082db05b4250868682db03a4250868f0df505460a8813b095203a420184a10eba1ac20a8c253076603a209dc4a1024312a435740e9801e048425380e908f60f743f94121894e13a407483930d2a1ff2074c131007605d42a4826e809308ac341403b8076012407483dd0fdd03a600780e90c2a00ec02485130c2205440c980d081d3012401d80e90d161bfc0c5873309d2048434a87f5116d048606980db025a1f8a01dc00f0c2a065c098816d009204842518173035a04ec1be803b161606643c24173809206b41be803b0ea21e1415782d882db2154090c615094605b40908053094601240d6813106fa206c0b980db166e08ac2f5854e8243065c25184ab024205b602484b2824301240d681af01ae04c440d875101b608b43c2812102da13541a941af80921b5a0d6c0490d4505b60908b1b09b200340b6419781d2012459a416b81ae0aaa03fc07f0e150546160804b0a0e142420c83148093003c30a8151032e128407484a702d60544098868d00920fdc3cc80190cd2066623e87ec809312840a884a701d21e6402480190cd20f8c3f64049809204ec0a8416b8c2a05440cb8049094204c402985eb09d616a42d3892f003205ac49b419780760df20b5c5a501a6114c31b816482a3003c0b581510c29064e20a839682e708dc0904151894e01240c9823706fa04863128b1b12f625b40ec8173001205440908aeb06fe10441a0832e8327014c250868d02621f943b785eb01b624ca0c7c96d125a07620c3c0db048a115c50b40cb81e6032a024c187001e03a40c584e9094e012423d87f30f321cdc380868d02be0f5c3f2822903f2115401d8241055e243a024c4a7030e03a40c5804904de139c27585b10ada1284334837d02d61a3401d8923055e1dba024c0e900921e620c3c18701d21a540c5418790aa13a425387f5001e128413781490bd61a3419e87e481d3061c07483dd1615063610f82a10a2a0ac416a418781d20f7458441318292061a074c131031a03a41be418d831e128425383db0fc904c6007818f0262064c2f64131831a034423d839308e603bc3818197088a19fc18b84b508da04c422a88a482630c5c31984730a36066c0cc8a4705f2105c1e981310875065e23d8630831b06340c7c16906f906360c6818f0327128c038418f894206362f5800f0e060df430a821f03b2037435341878e32061625186fe8127089410e8093013d060e225855a80270ea400940b18162220a0bfc4bb0cad05f6054818682e702dc2ed4145948e034205cc145018a2a1a040c0b9131602040048a8681d303a44e5863a82e327b4285407187b61f8a01dc1c7163600ec1568009001a15c40b684d900e225ea0b6c9ad06fe0d120b5c4a709420cb20b4c4e1074d05262538b3282830524186413f841a0b52054c06300ce0fba036c0a900d901fe01b807e82770fdc320841f0c6a28ac2f18a0c81cf039c3c5413189fa0b52092c40501ca0512040c4010546020207cc3a51302098c54e8a9701d503b6200841d0c1103a628d82b306b60b0432240e78932128c3b640e3883e274a070c6c71552195206ec54f116a08ac39340bf82261c3201dcb1b0076189203fc4c300fe02340e7409b86120bec129865307ae149204bc8ef14060f3a038c6c30241012e25c84b7013d012625184a10f2d006625384a10edd003e0388019001e0e5413884f30611003e00c80ed009208c44c3801909c626a404b804b013605fc0b9800f12f9026e2718019009208c44d480970096026c4be81c9093d026e02489870c9e08c414c80190912065c489409789c60064024823113520a6420f8097052a200458f89c1137e13d4561409789c6012411883ad09ba107c388404b80320124038804b01360124118829909c600644d4898702e211142c68695096229d404b80bf062e194205fc471033a11a204dc2810c8d012e024897d02fe01c44ec8019032e1b72024c01901da00642718049009602fc1d68287138a006411784e313520edc04d40bf8032012411784e304e226a41ca8071017e0cd432740bf809209c41178019032209a4092804b072a01c40f3809b00ca019c2e485df0bf61804315890702b6044c4e6864a8137006411784e304e2064413489a901ee1bcc04b84f709fa026c0c8869104d203e40c786130622027c05f898f0ca1026e074816880970064024822f04e20e5403884e3134a093c0be81830de6166c2e485df0bf6189c325404983ce012404d804b083e271400c864f0632199204dc09b03c201244ce80e101ba01c418984a104bd03860f3801904660a940bf84e30aae252c28980cb15c6167417b808b136e050206ec1e70136034c03880e702621284135409b809206ec0f040498092107c04d83fb0811026e02481e70095012600c807103ce)) (q (ReplayFast.packedGroup 6 0x2f4469808b010e042c08288a711620f2c10b88cf0ab2011c16d81408007000c45d4011817a0d5c4694003804a000c46788bb0022016e08283cb1161000e05a888500b222ec05d88c9002202f446980a1010e215c02f88cd006a000c1a5834f11a20b941f38a4915b605dc1ef88b90256051c042805b018205e2042c36b008e10cc29b85350a66158c04285431256084c0b14003817a234c1b588bb002216e42bf857d0aea15e4294804300060c32021c0b5110a22ec05288a70142022c0358043024e04ac1ef80a78e8a22e202fc8bb016a221405e88d306aa16e42bf85750b6d010e050808b014a01ac1b88192802302f446988d5085a235400888cf035a221445d8059008e02f4469836d0142010c058872b0af6043c1c5886b06960d3c1aa80bb11a223344648035098e235c19481968087017c05e88d306da043c43580bb119207c40f788cb118e010c2bf857d0aea14a405382e111a1029e05e88d30142023424680b3014e23140b3896b111e0744145818700dd02ce1a58355068e0b944664043817a234c050885707160d2c1a7804311a1017e46c805f00b2011c05e88d303e6130405888ba80870bcc1a34011817a234c46a836d0086004446882eb0312221405a80b710d623240f981ef01662364463857f068e149c1ac81ae83132354021801111a202f4469836d031214ac2b180b300bd062646a8043002223441758087031221ac05d88c9117607cc0f788d9118e0d1c246834b1222029c05283f9118a229c57281670c99061e09588b8802302f4469836d033215fc2be85270af214a4008805f919202ec0c74025821e21aa008c0bd11a6215c0f881f303de232c46c88c7004a22141a780a7118a059c00888cd0082028c43581b1030e22ea008c05f0b5a0f7c1f08127002222e20d8c08f010e0b8c19080210636119c53a4025918e02f44698857016a21ac45d80250212040c46288a703c608120d7c8fd1199066605e88d301420e2c1a7834d110a233405b88c903e60662021c043110a06b605a818e816702f446980a107160d2c1ba80bd11a6215c05988d90bc62a2a021c043117506662c988d90706235a021c8d50296016405e88d306da0284021856f081615ec1ef838b06960d3c0cc4043817a010c4358055087218120c9c8a7032623420ccc37511a1065e17283068327049c09588b9018a268205ec0bd031f21ac0c4c10f1175061e05288a6830722ec43581030212085c4534143828606e45084099855207b40f28079013105f631e8b2b0b7505862ac8264826f077409b853d0a7e245c2b58161048905ee139899e82ef0fa45604173890a1f44454416d852e0ed20b0c1db0599054e26c8a7112bd0546082810710cd04964bd84d91359048606b842f03d9043600587a08203043409081010216217a090c10d10b2216a08eca9d01d61564307411589421dd2079c03b04ed03c614d899081d308ec54a4081810203941818a4481c30d7418383c281bb08ec06188f0817f112c26640af846e0ae44b64099838a01a2049c191088e17e42ac8a950bdd024603c8124810311bc2e340138aca077c1e34005800a00cc20385e0800b003c019800b01020aa44aa818b052203440098407060215941e3800501ca0e6c0e282f0800b05ec0c080050bdd020634c84a109520f6c363400b801e002a034c3fb023a05f2024c423066d002e0058ab50065002e0198069080e012448589d109aa0204005840713a20a8c28a890b09aa020447a88fb00fa21e456f80c50122026416a4091950e22742828978810314541588a6713a6174c284400b8546101c03e887915be03140054049806601a404982b10122145447a849f05620adc040807500920e32040c407054602044e34093812600ca04cc50b0a12054c10083310b160fa41b140938546145416a88a3044a087430f850a801726c4078800b0e15020656f80c5151a170c2c54069806601a42538ab50fc101a6034807b843e074c52f837b009a0ee428e406994be0eec02684190836024c1bd83b9010203b2024c04b162500ce007804901a2037423d806908ee18cc0c580e902a201ec04c80af0536071c0798077030620dc0ba85ef047e00cc1e38451103e0e8c2cf40af81ba062c02480d115f2112204cc0dd03160124034847b06be03cc090406980d201ec02480d101d203740c58af908ee11ec27486bb0cde1e2404c8837022610d406980db078e06da04cc0991326064a03dc04901a211ec06e818b15f21ada034c04908f611cc06e818b01d2198c37384e706be1bc4375807b08d6157c0c482568093128407480dd031602bc03480490a9205d403b84e709d616a449788b701a612a444f80e0815f128402484e709d616a42ae80af00d222dc06d80dd01d2034c05f823d113e2cf205fc89f0f3d02be034804909ce03740c5848709d612a42a485a902ee157427384a10cfa19d447582af12ea147c057811480d3012427380dd09d616c4074818b017e2d2c25084a90bd21bc435781c700ee060c0b0871300d208fc2f74161894212a435785e907fe144c0b882bb0882034205fc0dd0092062c0748b4b09ce13ac2d4855d094201ee37886eb02c202fc56c4049969205b402440778536071c312807b00ee060c03084590b820a3c374804b0672124a0b6c0dd095205b4074818b09421ca435880f30eaa) (ReplayFast.packedGroup 6 0x8ec004801d0042162443940218002136411c823b0012007406b83a509c212540328021006e0ef417184ff079a1364280848e806f000426c849500ca007411c823b00420bd4068401d801200fc01e8037029e0074480840306ca0d9c19c8120803b002401f8087001200f407280f28013262400e80010012016426c83a5060a0dd4247898300820e0c01d804504ed007600481810039015624882590929007600483a5060a000402c803b04ee0e9458a805a8013000411c84d909c215dc29c800905fa260a004c001047213ec00082390476008426c83a50b120b8c247898109ea17441e8825b096205cc3e8848502162302000c963001204b44f7844b089a163406b83a509c2298c4c1835d130213d402a80f70002225c01d802106060e642e8815d13c21f4400e40018b2e0194030863313aa067c0ca81a10346000202ac009074a260c4f783d100ae0c84080401d8712230a004c00f13de1134225800901ae0074010889901d500761d2803f007a0394544808701e500261d280df00260efc27a817b01ee27bc1d283cf01be004c55d8381002a00240a981ff044219c2004c01b002a248407b823b0012035c1d28a89130603144f7801d00aa188402b8093073203c40a281a500fd015600e823b074a0efc4f78a890dbe03dc55d8375079e0e044908983010e035c270852f09a2023424980a102b2103c02a833302721b24042825d00a61fd40ae866100de0242050c0f70476035c13682671526066c0f6813906650236282848b1526079200ec23b074a03dc1e78abb07022a24043801d09c206f4193808d033a1b22046c0e9034e03ca043c95309ea1742009c23b01ee0ec4009800f01de0ef4270801b079e2b2454980d70a8d004e009800f01de0c04043406f88be01ba043c03b112609da009c013010e03dc11d8a92810f003c00980ef15ae007400a80090036083c56480d70a0613b2009c23b001e03bc1de80f90b1a037404381ab002612bc24f40878476003c07784e101f203dc55d83b1003a0054004801b041e0e040c8826d02b2118c2c681b30c5a127a042c151010900be28a8225129d009601785cd004a12e430f408590c6043c456400d811a021c56b85a30019020e0428082812b252c35082b7056a0be2046c3a5011a1c72048c8bd10fe0d4445f408f8946129c3a8400d801a21c2046c3b1003a00240704087874a260c1e8865b079d021654e80ef06362a0c1d2852c801b00240068a7d01f5020e03880ee810324dc32f407d836e2c0423a4071874a26ea037c869020e22ba035c5a50cbd00be0478095096e0092009c95d006e03bc009802e80bf003c13e405d80a613aa02dc98109ea13c202cc2a90121015e22280be80930fe4024405180561c82025c7a104bd011e06d83a30226151455987c0808b2c844c04043874a0202013c16d0015000612a886d111a236c0138000806b0c5c55d83ea80571c640158713094e0ecc380402b8d0a1c640a489010df500a62508029005500c620382a900fa050c1cd402b89461284038402987661e82008caef0021009e02280a2804b1b84505402380960e7a008c3750799000600088ba800718bc18940018086000408588a68003043c43580010062030c007805715aa03ac20280030022055c44983c90daa0afc17e88d70c66014c0bf81610cc20ddc22e4011821e21ac000803100ae003c0618ad501d6000c00880c907990046061810f10d600c400780eb0daa2b52001c3210da90006043808b000622ec0008885016a21ac00881270212060c453822f006e0472008c0030002221405a886b016e232405e88d3004e23541b688bb0296004426780ab118e05bc01a80cd011602340848183114e08dc1178037039601cc07540118002221401a80b7119202d401388d5117602f4469800301161c8c16288cb04c2060a000c02711aa22ec05e88d308620db4050805900220e2c2be857b0b0214a426780250e4601ac000802b00461cac462886b03422324108806e804b00a445388bb004a022c093812b014d00a605e88d3004e235445d843106da0284014812f00a223340238a5900d5011e01280bd11a6023c1a5834f0fb22342012c3df004a011c45c805b110a04ac45d405b804e000c26d83df008e0fb41fc84fd13ba0fcc45c8025024e021c45d8129114e031c01b8083121a0924118856704660d0c03f4047804a049c001808b019e047c11b8047110a02d40c140478006009409380cf0116047c14688c700ba0a2446581f7004e23540a6804710d622ec09788a70062048a023c0bd11a6009c46a836d004602b2012c8bb0006022c01288cb008e010a028c35514b216b2012c02711aa02f446980510e460b1446480bb0049014601388d5029602f4469843106da150c2c8840c808f033413080fa806b02d40814027804e22ec01a805b119d010e08288b0806b00d446680b5110a00b405e88d306aa16dc2b985790a52010a013c035119a02f4469886b008e233c0138050808f0f2c2304035817a234c01a836f06d6236446783830796235c0238103119602f446980bb0642232416788bb058a04f201ac035008f063c00184db017a234c05d88c9117610cc02383d105c60c84541845b0a0a0da446c40478006136c13080cd07961c7201ac8bb1196043c4358035021e21ac05d88c903e206b444280590006))) (q (q (ReplayFast.packedGroup 6 0x146c00840258612004c025401d8a2616cc00e81fc80170a6c005401987fe0062005c00b1651008e00585548043002c2ec401f801616d200ec00b11f1006e00587308033002c2ea40178016242a00ac00b1645001e00a8699000d0056003801306f9004607e8276801713e42f084df09c2002c12f84df09c2002c250831280171384003c0170022001c00a80af0b05001e005801b0022003c00f80070022002c019801b0cf2005400780190782009c1eb8ab710361a4c383893b0a9208540ba80770d890066007800b003600cc2748021007605d401984e9003a15240214015800e002c00d8011001e005400c801f8066132c582874910821a7441e80db08f222da00cc4e9003200761eb807c80330064019867909d616a42d8892f0aba15b433b837302ea00740b583c10b06150455b401980660f5c38340158016003c00a803b02ea00dc00c85a8802b001c005801b0022003c00a8b050f36007c4a8800f160e001c3cd8011160a00dc2d4853b0016128440486930eea035431f401f869600dc2d8856d0b5224bc29d85a700a600ac40f881b0d2e1ddc27284431246057c2d2893b02ca07c42d083a1026604440898acf1015005601b85a9125e004400783d70996036400a401b8022006c3dd401d8ce6199a00dcaf9002d002e00d80250022160c00581c7053a008c0f581e90442060400e812500ce007a00ec1c7053a008c0f5818103d20884031801c80470a74030807300f2007c00ec11b022e008a00dc4130022009400e800f09d2002c1e089f709ce2be401384eb0b5224bc01483d70036206c3ba802d0fc500a626585f51619009e2748ad300fa11e42324025802e00442748025015e026a012c025006e16a40078027005200bc08a802d925e12840168706805f00dc2d4892f00561ddc016c5cf126d00a601486c70952206a014c4a10bed009e0138011001e0f5c2654027804a00dc2d4855d125e0044007802702ea0f5c17d865f00620052013c0370b5224bc1eb803c804b009400883d71619009600d87e509421f8a00dc4a70946206a00bc0290d7100463ad83b306fa0ecc0088017015e00ec00780370b5224bc0988175001e1694122876b1679005e00880370b5224bc0078017076600ec0ba87170b4a039a00bc27b0023001c274800b0196004421b8033001e13a400b805109460ecc37f40178a9205d41d9803a802300cc026800f0a26002c372873b0e8619ac023872507660042005c18b000f001c28a82b715e1001e016849f0016145400382b1009e005a003c00b0082101c01680270036001c0128075007200ba020c37d005b00b40138040809f142c1c285088083004c0864039854602e456f402d801601ec00581d30072022c04e802c80730df4005801b0a2a00e4020850d0832005a020c1d3056a0ac41c780ed087a01d432440398a2a0a8c02081d3071e10f420c8505005e027a013c60d0017002c4b180d1009e00dc2d4892f004e003c480803902aa16fc49b404f801600dc2d48027001e00ec0ba8019925e013c09885a50031013e01d8175125e04c42d285aa8017034428a804f001603f41be400b81a2002c02781690c3a0252027c0d1021a012600984d6804f29a40c68027052e145417d837d07ae13b4014881a8083080409f402d8836173200dc41f0035005e151894f05a6005c0fa401b81c61454020804900aa022c02780410092108402a837d011609fc151821b00e600b400d4055884209fc2e640498a2a0104071850b056e013c1be851501c6010428582b7009e00ec0ba804d0b96002c007808909d20a844ff8131161a0f5c1e0807d0a91010e04787328083038c24f86150a2a0fe448580a909a601241f6850b141616f411189a702fa27ca01ec06b099500e609d86ad094a00aa01bc0d1006e000426b40378ac2017401485ea800b00e40028037107500163f6803d001e1c34419877b0082001411580530026202c021869b07ae1d6c417404387ae036c168403d80821fb44198005015e00f2020c6cd095220ca01ec49b107100e601c803d01a2010c25085ff0081010e250801310520f5c404404189461f9a01ec037094220d201cc4a1094a1b2a01bca5101a100d602688428063034c018401f92f6071c11f8293057a008a00ec005161a0f5c253800509421f9200dc2a907f6026401c8068802b0204265401380260342008c1c7092e05c407a82bd0a0a025c0088124802700042708901003a0c0c00983eb006a006c00a80cd075e1852009ca510002004c00f800b006d007e009816914a2240400f81fc805b25040f6401390aa240400080d7074a1384016803d0066062c2028a6312ca010c06f84ff09de004c280811901f6219201eca51006f240413b402d94a2003c4808001074a09dc01083dd0cf221043a4883d045211e42a780d301aa298c34e4021830a014200ec00f13060e9400e803d10e6030c36a8a9d004200044a984f5149e017c371802d0d920c944dd402d804200044a984f5003a293c02f86d50dc61b7c48081d103520dd401b832712ba186c3fa888d1182239c47088e9005a10cc0364037803a260c1d2803d10e6030c010800112a613d4527805f0d91008643e8921120209dc00fc3dd161900764a984f5149e240436a80f28027007c22681c500a9000606880010cb1002600980ea80030e9400780010472) (ReplayFast.packedGroup 3 0x4201800a8003260400c8953007e00041d285d1112609d42798621000e2b1c00e849f01be00fc00083a50be203fc00d8022803b28a407f849e80170004005401980020042009c41500260ffc4844013802621f400c8016802721f4005400980260042003c03f001100160038004802f001c13b4011800e0c22005c00705910016012800f0e36001400e8024800b1a9406a800b07fa0044002878700421ebc0ad8017026e1b6200bc29b003d001600283fd01aa24dc0898a9b0a9a154c0ad854b0a7e1ebc142813503ae005c36c4011885600d2005c42b006a001400887870612002c13b4011903a1a942c287af01a2)) (q (ReplayFast.packedGroup 2 0x64f580008007120c000c0010006004c0018513002e001400a8010800b0014001801707fe003c0b5801e800b1d6c001c0050942000a000c0090002260427a8045149e11fc003400180020124038800b0a222bd4141400b8092003c00086d512a6020c27a8aa2800f227c4c1800d0003003c00084f50ba2) (ReplayFast.packedGroup 0 0x800301a1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15831 : (runProg 6 (evenMask 217) (s15831,get4 s15831 0) p15831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h36 h44 h46 h54 h64 h80 h84 h107 h108 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5747 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1165 71),(R u126 Z2390 126),Z4464⟩,⟨⟨Z296,(R Z6934 u80 80),Z296,Z296⟩,(R (R Z1469 u30 30) u61 61),(R u84 Z2702 84),(R Z4992 u36 36)⟩,⟨(R u44 (R u12 Z550 12) 44),Z1749,(R u127 Z3245 127),(R Z5370 u120 120)⟩,⟨(R u84 Z902 84),(R u71 Z2021 71),Z3692,(R Z5569 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5781,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u84 Z1220 84),(R u107 Z2440 107),(R Z4628 u114 114)⟩,⟨⟨Z334,(R (R Z7072 u28 28) u80 80),Z334,Z334⟩,(R u126 Z1541 126),(R u62 (R u54 Z2783 54) 62),(R Z5042 u114 114)⟩,⟨Z647,Z1848,Z3335,(R Z5415 u120 120)⟩,⟨(R u84 Z1008 84),Z2083,Z3829,Z5615⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5840 u114 114) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2506 u80 80) u108 108),(R Z4698 u120 120)⟩,⟨⟨Z387,(R (R Z7451 u28 28) u80 80),Z387,Z387⟩,(R u127 Z1598 127),Z2888,Z5266⟩,⟨(R Z702 u80 80),Z1911,Z3458,(R Z5470 u120 120)⟩,⟨Z1053,(R Z2185 u108 108),(R Z4098 u114 114),(R Z5670 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6754 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1379,Z2623,(R Z4946 u114 114)⟩,⟨⟨Z476,(R Z7746 u28 28),Z476,Z476⟩,(R u1 Z1672 1),(R u126 (R u121 Z2997 121) 126),(R Z5310 u120 120)⟩,⟨(R u12 Z777 12),(R Z1973 u118 118),Z3595,(R Z5524 u36 36)⟩,⟨Z1105,Z2310,Z4274,Z5710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5762 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1172 71),Z2401,(R (R Z4492 u36 36) u114 114)⟩,⟨⟨(R u71 Z319 71),(R Z6995 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1485,Z2757,Z5002⟩,⟨(R u12 Z557 12),(R Z1762 u114 114),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z5379 u120 120)⟩,⟨Z917,Z2044,Z3715,(R Z5578 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5817 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1239 57),(R u127 (R u107 Z2446 107) 127),(R Z4640 u120 120)⟩,⟨⟨(R u7 Z338 7),(R Z7135 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u126 Z1546 126),(R u62 (R u54 Z2790 54) 62),(R Z5054 u120 120)⟩,⟨Z653,Z1860,Z3373,(R Z5440 u120 120)⟩,⟨(R u84 Z1012 84),(R u121 Z2117 121),Z3859,Z5636⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5850 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1322,(R u121 Z2548 121),(R Z4712 u120 120)⟩,⟨⟨(R u65 Z422 65),(R Z7578 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2903 u64 64),Z5275⟩,⟨(R u7 Z713 7),Z1923,Z3519,(R Z5488 u114 114)⟩,⟨Z1067,(R u107 Z2228 107),Z4116,(R (R Z5687 u36 36) u114 114)⟩⟩,⟨⟨⟨Z247,(R Z6792 u80 80),Z247,Z247⟩,(R Z1391 u123 123),(R Z2660 u123 123),Z4958⟩,⟨⟨Z486,(R Z7761 u28 28),Z486,Z486⟩,(R u65 Z1695 65),Z3071,Z5333⟩,⟨(R u65 Z845 65),(R u7 Z1981 7),Z3616,(R Z5530 u36 36)⟩,⟨(R Z1126 u118 118),Z2336,(R Z4304 u120 120),Z5727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5770,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,Z2429,(R Z4532 u114 114)⟩,⟨⟨(R u71 Z324 71),Z7039,(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1496 u125 125),(R (R Z2767 u118 118) u125 125),Z5014⟩,⟨Z599,Z1794,(R u127 (R u126 Z3291 126) 127),(R Z5397 u114 114)⟩,⟨(R u84 Z952 84),Z2061,Z3750,(R Z5590 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5821,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),Z2463,(R Z4674 u114 114)⟩,⟨⟨(R u7 Z343 7),(R Z7217 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u127 Z1583 127),(R u127 Z2862 127),(R Z5219 u120 120)⟩,⟨(R (R Z675 u30 30) u46 46),(R Z1869 u108 108),Z3390,(R (R Z5451 u36 36) u120 120)⟩,⟨(R u84 Z1018 84),(R u121 (R u107 Z2125 107) 121),Z3864,(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5860 u114 114) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1339,(R u54 Z2561 54),Z4921⟩,⟨⟨(R u65 Z431 65),(R Z7591 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1654,(R u121 Z2951 121),(R Z5295 u120 120)⟩,⟨(R u71 Z745 71),Z1931,Z3566,(R (R Z5496 u114 114) u120 120)⟩,⟨Z1076,(R (R (R u107 Z2239 107) u108 108) u123 123),Z4212,(R (R Z5693 u36 36) u114 114)⟩⟩,⟨⟨⟨Z285,Z6887,Z285,Z285⟩,(R u84 Z1422 84),(R Z2665 u123 123),Z4971⟩,⟨(R Z490 u76 76),(R u65 Z1703 65),(R (R Z3120 u108 108) u123 123),(R Z5349 u120 120)⟩,⟨(R u65 Z856 65),(R u7 Z1990 7),Z3642,Z5540⟩,⟨(R u7 Z1137 7),(R Z2346 u125 125),(R Z4358 u120 120),Z5734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5775 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1209 84),(R u127 Z2435 127),Z4548⟩,⟨⟨(R u71 Z329 71),Z7057,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u126 Z1533 126),(R u62 (R u54 Z2774 54) 62),Z5019⟩,⟨Z629,(R u107 Z1805 107),(R u126 Z3303 126),(R (R Z5405 u114 114) u120 120)⟩,⟨(R u84 Z1001 84),(R Z2077 u120 120),Z3763,(R Z5605 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5832 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1276 121),(R (R Z2502 u80 80) u108 108),(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R u71 Z364 71),(R Z7322 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u127 Z1592 127),(R u127 Z2866 127),(R (R Z5252 u36 36) u114 114)⟩,⟨Z696,Z1900,Z3451,Z5465⟩,⟨Z1023,(R (R Z2161 u46 46) u58 58),Z3881,(R Z5661 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6731,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1364 u28 28),(R Z2584 u58 58),Z4941⟩,⟨⟨(R u12 Z456 12),(R Z7596 u28 28),(R u12 Z456 12),(R u12 Z456 12)⟩,(R Z1658 u80 80),(R u121 Z2962 121),(R Z5301 u114 114)⟩,⟨(R u71 Z751 71),Z1957,Z3575,(R Z5506 u120 120)⟩,⟨Z1088,(R u44 (R u12 Z2255 12) 44),(R Z4232 u114 114),(R (R Z5699 u36 36) u120 120)⟩⟩,⟨⟨⟨Z290,Z6901,Z290,Z290⟩,(R u84 Z1435 84),Z2671,(R Z4979 u36 36)⟩,⟨(R u107 Z538 107),Z1729,(R u126 Z3205 126),(R (R Z5357 u36 36) u114 114)⟩,⟨Z882,(R u71 Z2013 71),Z3663,Z5549⟩,⟨(R u7 Z1146 7),(R u126 Z2382 126),(R Z4410 u120 120),(R (R Z5740 u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5748,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1167 71),(R u126 Z2391 126),(R Z4474 u36 36)⟩,⟨⟨Z298,(R Z6937 u80 80),Z298,Z298⟩,(R (R Z1470 u30 30) u61 61),(R u84 Z2712 84),(R Z4995 u36 36)⟩,⟨(R u12 Z551 12),Z1753,(R u127 Z3247 127),Z5374⟩,⟨(R u84 Z904 84),(R u71 Z2022 71),Z3694,Z5570⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5783 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1222,(R u127 Z2441 127),Z4630⟩,⟨⟨(R u7 Z335 7),(R Z7073 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u126 Z1542 126),(R u62 (R u54 Z2786 54) 62),(R (R Z5044 u114 114) u120 120)⟩,⟨Z649,Z1850,Z3341,Z5421⟩,⟨(R u84 Z1009 84),(R u57 Z2089 57),Z3833,Z5630⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5841 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2509 57),(R Z4700 u120 120)⟩,⟨⟨(R u65 Z415 65),(R Z7481 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1600,(R u54 Z2891 54),Z5270⟩,⟨Z703,Z1914,Z3469,(R Z5482 u114 114)⟩,⟨Z1054,(R Z2186 u108 108),(R Z4100 u114 114),(R Z5680 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6762,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1384,Z2642,(R Z4949 u120 120)⟩,⟨⟨Z483,(R Z7753 u28 28),Z483,Z483⟩,(R u65 Z1689 65),(R u126 (R u121 Z2998 121) 126),Z5313⟩,⟨Z782,(R Z1974 u118 118),Z3613,(R Z5525 u36 36)⟩,⟨Z1108,(R (R Z2318 u46 46) u61 61),Z4284,(R Z5711 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5765 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1174 71),(R Z2423 u43 43),(R Z4494 u36 36)⟩,⟨⟨(R u71 Z320 71),(R Z6996 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1487,Z2758,(R Z5006 u114 114)⟩,⟨(R u44 (R u12 Z559 12) 44),(R Z1763 u114 114),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z5390⟩,⟨(R Z938 u20 20),(R Z2052 u36 36),Z3733,(R Z5581 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5818,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1242 57),Z2454,Z4644⟩,⟨⟨(R u7 Z340 7),(R (R Z7192 u28 28) u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1547,(R u62 (R u54 Z2792 54) 62),Z5198⟩,⟨Z654,(R Z1865 u108 108),Z3380,(R Z5446 u36 36)⟩,⟨(R u84 Z1013 84),(R u121 Z2119 121),Z3860,(R Z5638 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5855 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1336,(R u121 Z2550 121),Z4716⟩,⟨⟨(R u65 Z424 65),(R Z7588 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2940 57),(R Z5286 u114 114)⟩,⟨(R u7 Z714 7),Z1924,Z3546,(R Z5491 u120 120)⟩,⟨Z1070,(R u107 Z2233 107),Z4192,(R Z5689 u36 36)⟩⟩,⟨⟨⟨Z269,(R Z6808 u28 28),Z269,Z269⟩,(R Z1392 u123 123),(R Z2661 u123 123),(R Z4960 u114 114)⟩,⟨(R Z487 u76 76),(R u65 Z1698 65),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5337 u120 120)⟩,⟨(R u65 Z847 65),(R u7 Z1984 7),Z3618,(R Z5536 u114 114)⟩,⟨(R Z1127 u118 118),(R Z2342 u125 125),Z4308,Z5728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5771 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1191,(R u127 Z2430 127),Z4534⟩,⟨⟨(R u71 Z325 71),(R Z7043 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1497 u125 125),(R (R Z2769 u118 118) u125 125),(R Z5015 u114 114)⟩,⟨Z609,(R u107 Z1796 107),(R u127 (R u126 Z3293 126) 127),(R Z5400 u120 120)⟩,⟨Z969,Z2067,Z3754,(R (R Z5592 u36 36) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5825 u114 114) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1270 121),(R u44 Z2472 44),(R Z4676 u114 114)⟩,⟨⟨(R u7 Z344 7),(R Z7293 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u127 Z1586 127),Z2863,(R Z5229 u114 114)⟩,⟨(R (R Z676 u30 30) u46 46),(R Z1870 u108 108),Z3441,(R Z5458 u114 114)⟩,⟨(R u84 Z1019 84),(R u121 Z2126 121),Z3866,(R Z5650 u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5866 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1340,(R u54 Z2567 54),Z4927⟩,⟨⟨Z440,(R Z7592 u28 28),Z440,Z440⟩,(R Z1655 u80 80),(R u121 Z2952 121),Z5296⟩,⟨(R u71 Z746 71),(R u54 Z1934 54),Z3569,(R Z5497 u114 114)⟩,⟨Z1079,(R (R (R u107 Z2240 107) u108 108) u123 123),Z4214,(R (R Z5694 u36 36) u114 114)⟩⟩,⟨⟨⟨Z287,Z6889,Z287,Z287⟩,(R u84 Z1425 84),Z2666,(R Z4973 u114 114)⟩,⟨Z491,(R u65 Z1704 65),(R (R Z3121 u108 108) u123 123),Z5350⟩,⟨Z859,(R u71 Z2007 71),Z3644,Z5543⟩,⟨(R u7 Z1139 7),(R Z2347 u125 125),Z4364,(R Z5735 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5776 u114 114) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1210,(R u127 Z2437 127),(R Z4566 u114 114)⟩,⟨⟨(R u71 Z330 71),(R Z7058 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1535 126),(R u62 (R u54 Z2777 54) 62),(R Z5033 u120 120)⟩,⟨Z631,Z1814,(R u126 Z3306 126),(R Z5406 u114 114)⟩,⟨(R u84 Z1004 84),(R Z2080 u120 120),Z3776,(R Z5611 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5835 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1277 121),(R (R Z2503 u80 80) u108 108),(R (R Z4684 u114 114) u120 120)⟩,⟨⟨(R u71 Z366 71),(R (R Z7413 u28 28) u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u127 Z1594 127),(R u127 Z2868 127),(R (R Z5255 u36 36) u120 120)⟩,⟨(R Z699 u80 80),Z1903,Z3452,(R Z5467 u114 114)⟩,⟨Z1032,Z2171,Z4056,(R Z5665 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6733 u80 80),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1370,Z2613,Z4942⟩,⟨⟨Z459,(R Z7650 u28 28),Z459,Z459⟩,Z1659,(R u121 Z2963 121),(R Z5304 u120 120)⟩,⟨(R u12 Z770 12),Z1961,Z3589,(R Z5509 u36 36)⟩,⟨(R u54 Z1089 54),(R u44 (R u12 Z2258 12) 44),(R Z4242 u120 120),(R Z5700 u36 36)⟩⟩,⟨⟨⟨Z292,(R Z6917 u80 80),Z292,Z292⟩,(R u84 Z1438 84),Z2677,(R Z4985 u114 114)⟩,⟨(R Z540 u76 76),Z1739,(R u126 Z3206 126),(R (R Z5360 u36 36) u120 120)⟩,⟨(R u84 Z891 84),(R u71 Z2016 71),Z3689,(R Z5563 u120 120)⟩,⟨(R u71 Z1158 71),(R u126 Z2384 126),Z4416,(R Z5741 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5750 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1169 71),(R u126 Z2393 126),(R Z4485 u36 36)⟩,⟨⟨(R u7 Z317 7),(R Z6961 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1472 u30 30) u61 61),(R (R Z2713 u114 114) u120 120),(R (R Z4996 u36 36) u114 114)⟩,⟨(R u44 (R u12 Z553 12) 44),Z1756,(R u127 Z3257 127),Z5375⟩,⟨Z907,(R u71 Z2023 71),Z3696,(R (R Z5574 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5784,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1225 84),(R u127 Z2443 127),Z4632⟩,⟨⟨(R u7 Z336 7),(R Z7085 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u126 Z1544 126),(R u62 (R u54 Z2787 54) 62),(R Z5045 u114 114)⟩,⟨Z651,Z1851,Z3351,(R Z5425 u114 114)⟩,⟨(R u84 Z1010 84),(R u121 (R u107 Z2112 107) 121),Z3854,(R Z5632 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5844 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2544 121),Z4702⟩,⟨⟨(R u65 Z418 65),(R Z7491 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1614,(R u54 Z2894 54),(R Z5271 u114 114)⟩,⟨(R Z704 u80 80),Z1919,Z3472,Z5483⟩,⟨Z1056,Z2187,Z4108,(R (R Z5681 u36 36) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6783 u28 28) u80 80),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1389 u123 123),Z2645,Z4950⟩,⟨⟨Z484,(R Z7754 u28 28),Z484,Z484⟩,(R u65 Z1692 65),(R u57 Z3020 57),(R Z5321 u114 114)⟩,⟨(R u1 Z823 1),(R Z1975 u118 118),Z3614,(R (R Z5526 u36 36) u114 114)⟩,⟨(R Z1124 u118 118),(R (R Z2319 u46 46) u61 61),(R Z4290 u114 114),(R Z5714 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5766,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1175 71),(R Z2425 u63 63),(R (R Z4502 u36 36) u120 120)⟩,⟨⟨(R u71 Z321 71),(R Z6999 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1490,Z2761,(R Z5009 u120 120)⟩,⟨(R u44 (R u12 Z561 12) 44),(R (R Z1787 u36 36) u43 43),(R u127 (R Z3261 u125 125) 127),(R Z5394 u120 120)⟩,⟨(R u84 Z947 84),(R Z2055 u36 36),Z3737,Z5582⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5819,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1248 57),(R u44 Z2459 44),(R Z4650 u114 114)⟩,⟨⟨(R u7 Z341 7),(R Z7200 u80 80),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,Z2825,(R Z5202 u114 114)⟩,⟨Z657,(R Z1866 u108 108),Z3382,(R (R Z5448 u36 36) u114 114)⟩,⟨(R u84 Z1014 84),(R u121 (R u107 Z2121 107) 121),Z3861,(R (R Z5640 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5857 u114 114) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1337,(R u121 Z2551 121),(R Z4722 u120 120)⟩,⟨⟨(R u65 Z427 65),(R Z7589 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2947 57),(R Z5289 u120 120)⟩,⟨(R u7 Z725 7),Z1925,Z3563,(R Z5494 u114 114)⟩,⟨Z1072,(R (R (R u107 Z2236 107) u108 108) u123 123),Z4194,(R (R Z5690 u36 36) u120 120)⟩⟩,⟨⟨⟨Z270,(R Z6846 u28 28),Z270,Z270⟩,(R Z1393 u123 123),(R Z2663 u123 123),(R Z4963 u120 120)⟩,⟨(R Z488 u76 76),(R u65 Z1700 65),(R (R Z3118 u108 108) u123 123),Z5338⟩,⟨(R u65 Z849 65),(R u7 Z1986 7),Z3619,Z5538⟩,⟨(R Z1128 u118 118),(R Z2344 u125 125),(R Z4346 u114 114),(R Z5729 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5772,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1197,(R u127 (R u107 Z2433 107) 127),Z4540⟩,⟨⟨(R u71 Z326 71),Z7054,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1498 u125 125),(R (R Z2770 u118 118) u125 125),Z5017⟩,⟨Z621,Z1797,(R u127 (R u126 Z3294 126) 127),Z5401⟩,⟨(R u84 Z997 84),Z2071,Z3756,(R (R Z5595 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5826 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R (R Z2478 u46 46) u64 64),(R Z4678 u114 114)⟩,⟨⟨(R u71 Z361 71),(R Z7295 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u127 Z1588 127),Z2864,(R Z5232 u120 120)⟩,⟨(R (R Z677 u30 30) u46 46),Z1893,Z3446,Z5460⟩,⟨(R u84 Z1020 84),(R u121 Z2128 121),Z3868,(R (R Z5657 u36 36) u114 114)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5869 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1341,(R u54 Z2573 54),(R Z4934 u120 120)⟩,⟨⟨(R u12 Z452 12),(R Z7594 u28 28),(R u12 Z452 12),(R u12 Z452 12)⟩,(R Z1656 u80 80),(R u121 Z2953 121),(R Z5299 u114 114)⟩,⟨(R u71 Z748 71),Z1937,Z3570,(R Z5500 u120 120)⟩,⟨Z1082,(R (R u107 Z2241 107) u123 123),Z4216,(R (R (R Z5695 u36 36) u114 114) u120 120)⟩⟩,⟨⟨⟨Z288,(R Z6891 u28 28),Z288,Z288⟩,(R u84 Z1429 84),Z2667,(R Z4976 u120 120)⟩,⟨(R Z492 u76 76),Z1706,(R u126 Z3202 126),(R Z5353 u36 36)⟩,⟨Z864,(R u71 Z2010 71),Z3645,(R Z5545 u114 114)⟩,⟨(R u7 Z1141 7),(R u126 Z2377 126),Z4384,(R Z5738 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5777 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1213 84),(R u107 Z2438 107),(R Z4568 u114 114)⟩,⟨⟨(R u71 Z331 71),(R Z7068 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u126 Z1536 126),(R u62 (R u54 Z2780 54) 62),(R Z5036 u114 114)⟩,⟨Z632,Z1845,Z3331,(R Z5409 u120 120)⟩,⟨(R u84 Z1005 84),(R Z2081 u120 120),Z3823,Z5613⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5838 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1279 121),(R Z2504 u80 80),(R Z4686 u114 114)⟩,⟨⟨(R u71 Z367 71),(R Z7415 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u127 Z1595 127),(R u127 Z2869 127),(R Z5262 u114 114)⟩,⟨(R Z700 u80 80),Z1905,Z3454,Z5468⟩,⟨Z1046,Z2180,Z4058,(R (R Z5666 u36 36) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6734,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1372,Z2619,Z4944⟩,⟨⟨Z472,(R Z7742 u28 28),Z472,Z472⟩,(R u1 Z1663 1),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5307 u120 120)⟩,⟨(R u12 Z771 12),Z1965,Z3591,Z5519⟩,⟨(R u54 Z1092 54),(R u44 (R u12 Z2261 12) 44),Z4246,(R (R Z5702 u36 36) u120 120)⟩⟩,⟨⟨⟨Z293,Z6920,Z293,Z293⟩,(R Z1443 u76 76),Z2700,(R Z4988 u120 120)⟩,⟨(R u12 Z547 12),Z1740,(R u126 Z3209 126),Z5363⟩,⟨(R u84 Z892 84),(R u71 Z2018 71),Z3690,Z5564⟩,⟨(R u71 Z1161 71),(R u126 Z2386 126),(R Z4446 u114 114),(R Z5744 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5761,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1171 71),(R u126 Z2394 126),(R (R Z4490 u36 36) u114 114)⟩,⟨⟨(R u71 Z318 71),(R Z6993 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1484,Z2719,(R (R Z4999 u36 36) u120 120)⟩,⟨(R u44 (R u12 Z555 12) 44),(R Z1761 u114 114),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z5376 u114 114)⟩,⟨(R Z915 u114 114),Z2030,Z3708,(R Z5575 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5786 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1235,(R u127 (R u107 Z2444 107) 127),Z4636⟩,⟨⟨(R u7 Z337 7),(R Z7097 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u126 Z1545 126),(R u62 (R u54 Z2789 54) 62),(R Z5048 u120 120)⟩,⟨Z652,Z1854,Z3353,(R Z5428 u120 120)⟩,⟨(R u84 Z1011 84),(R u121 Z2115 121),Z3858,(R Z5635 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5847 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1317,(R u121 Z2547 121),(R Z4710 u120 120)⟩,⟨⟨(R u65 Z421 65),(R Z7568 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2897,(R Z5274 u120 120)⟩,⟨(R u7 Z707 7),Z1920,Z3498,(R Z5485 u120 120)⟩,⟨Z1058,(R Z2188 u108 108),(R Z4110 u120 120),(R (R Z5684 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6791 u80 80),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1390 u123 123),Z2651,Z4952⟩,⟨⟨Z485,(R Z7757 u28 28),Z485,Z485⟩,(R u65 Z1694 65),(R u57 Z3022 57),(R Z5324 u120 120)⟩,⟨(R u65 Z843 65),(R Z1976 u118 118),Z3615,(R (R Z5529 u36 36) u120 120)⟩,⟨(R Z1125 u118 118),Z2332,(R Z4302 u120 120),(R Z5726 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5768 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u107 Z2428 107),(R Z4506 u36 36)⟩,⟨⟨(R u71 Z322 71),(R Z7038 u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1495 u125 125),(R (R Z2766 u118 118) u125 125),Z5013⟩,⟨(R u44 (R u12 Z564 12) 44),(R u107 Z1793 107),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5395⟩,⟨(R u84 Z948 84),Z2058,Z3739,(R Z5584 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5820 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1265 121),(R u44 Z2461 44),(R Z4662 u120 120)⟩,⟨⟨(R u7 Z342 7),(R Z7201 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1554,(R Z2850 u63 63),(R Z5205 u120 120)⟩,⟨Z663,(R Z1868 u108 108),Z3386,(R Z5450 u36 36)⟩,⟨(R u84 Z1017 84),(R u121 (R u107 Z2123 107) 121),Z3862,(R Z5641 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5858 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1338,(R Z2556 u114 114),(R Z4724 u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z7590 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1653 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5292 u114 114)⟩,⟨(R u71 Z742 71),Z1928,Z3564,(R Z5495 u114 114)⟩,⟨Z1075,(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z4208 u36 36),(R Z5691 u36 36)⟩⟩,⟨⟨⟨Z271,Z6885,Z271,Z271⟩,Z1421,(R Z2664 u123 123),Z4964⟩,⟨(R Z489 u76 76),(R u65 Z1701 65),(R Z3119 u123 123),Z5345⟩,⟨(R u65 Z854 65),(R u7 Z1987 7),Z3620,(R Z5539 u120 120)⟩,⟨(R u7 Z1132 7),(R Z2345 u125 125),Z4350,(R Z5732 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5774 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1205 u20 20),(R u107 Z2434 107),(R Z4542 u120 120)⟩,⟨⟨(R u71 Z327 71),Z7056,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u126 Z1530 126),(R Z2771 u125 125),(R Z5018 u120 120)⟩,⟨Z628,(R u107 Z1799 107),(R u126 Z3302 126),(R Z5404 u114 114)⟩,⟨(R u84 Z998 84),Z2074,Z3762,(R Z5602 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5829 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1274 121),(R Z2501 u108 108),(R Z4680 u114 114)⟩,⟨⟨(R u71 Z363 71),(R Z7296 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u127 Z1589 127),(R u127 Z2865 127),Z5245⟩,⟨(R (R Z678 u30 30) u46 46),Z1899,Z3449,(R Z5461 u120 120)⟩,⟨(R u84 Z1022 84),Z2136,Z3875,(R (R Z5660 u36 36) u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6410 u28 28),(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1363 u28 28),(R u54 Z2579 54),(R Z4940 u36 36)⟩,⟨⟨(R u12 Z453 12),(R Z7595 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,(R Z1657 u80 80),(R u121 Z2961 121),(R (R Z5300 u114 114) u120 120)⟩,⟨(R u71 Z749 71),(R u54 Z1940 54),Z3572,(R Z5503 u120 120)⟩,⟨(R u54 Z1086 54),(R u44 Z2254 44),Z4228,(R (R Z5696 u36 36) u114 114)⟩⟩,⟨⟨⟨Z289,Z6892,Z289,Z289⟩,(R u84 Z1431 84),Z2668,Z4977⟩,⟨(R u107 Z535 107),Z1712,(R u126 Z3203 126),(R Z5356 u36 36)⟩,⟨Z873,(R u71 Z2012 71),Z3651,(R Z5548 u120 120)⟩,⟨(R u7 Z1143 7),(R u126 Z2380 126),Z4396,(R Z5739 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5780 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1219 84),(R u127 (R u107 Z2439 107) 127),(R Z4578 u120 120)⟩,⟨⟨(R u71 Z333 71),(R Z7070 u80 80),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u126 Z1539 126),(R u62 (R u54 Z2781 54) 62),Z5040⟩,⟨Z646,Z1847,Z3333,(R Z5412 u120 120)⟩,⟨(R u84 Z1007 84),(R Z2082 u120 120),Z3824,(R Z5614 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5839 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1280 121),(R (R Z2505 u80 80) u108 108),(R Z4688 u114 114)⟩,⟨⟨(R u71 Z370 71),(R Z7417 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u127 Z1597 127),(R Z2874 u120 120),(R Z5265 u120 120)⟩,⟨(R Z701 u80 80),Z1909,Z3456,Z5469⟩,⟨Z1051,(R Z2183 u108 108),Z4082,(R (R Z5669 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6749 u80 80),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1373,Z2620,Z4945⟩,⟨⟨Z473,(R Z7743 u28 28),Z473,Z473⟩,(R u1 Z1666 1),(R u126 (R u121 Z2992 121) 126),Z5308⟩,⟨Z774,(R Z1971 u118 118),Z3593,(R Z5522 u36 36)⟩,⟨(R u54 Z1095 54),Z2295,Z4248,(R (R Z5705 u36 36) u120 120)⟩⟩,⟨⟨⟨Z295,(R Z6933 u80 80),Z295,Z295⟩,Z1461,(R u84 Z2701 84),Z4989⟩,⟨(R u12 Z548 12),Z1743,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z5367 u114 114)⟩,⟨(R u84 Z901 84),(R u71 Z2019 71),Z3691,(R Z5566 u114 114)⟩,⟨(R u71 Z1163 71),(R u126 Z2388 126),(R Z4458 u120 120),Z5745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15831 ok15831)
