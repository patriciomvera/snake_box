import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s37453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83569997447179) (lf 57349) (lf 57349)) (node (lf 101166882275464) (lf 1144008871808679980) (lf 101166882275464) (lf 101166882275464)) (node (lf 4899512329) (lf 963882477557563468) (lf 4899512329) (lf 4899512329)) (node (lf 17114718439) (lf 7010510420318724866056) (lf 17114718439) (lf 17114718439))) (node (node (lf 11543879812) (lf 1035945568885194763) (lf 11543879812) (lf 11543879812)) (node (lf 3959873587) (lf 1144013269855191092) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 9372063007504822370404) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105565) (lf 720660609754202138) (lf 2105565) (lf 2105565))) (node (node (lf 18143619768329) (lf 9371765728147973521432) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 8043645209526441345082) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1549304248285069336) (lf 137998776467478) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3473693) (lf 130854232637544) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 5570650179) (lf 9371864829330008408128) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 1130512369932877872) (lf 6913040483) (lf 6913040483)) (lf 3342673))) (node (node (node (lf 1335443) (lf 837768490630152203) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 7379562419573154644020) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1035940071595622476) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 7674728314962298044424) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 1035953265466703883) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 8043645207327418089526) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 1130511267736879112) (lf 1728659) (lf 1728659)) (node (lf 17249067257) (lf 909828290536620064) (lf 17249067257) (lf 17249067257))) (node (node (lf 6789122479188201341064) (lf 8486367048604578218008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 7896125300132025040954) (lf 12953559213) (lf 12953559213)) (node (lf 9224362949183415074970) (lf 1130493677161185312) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244331)) (node (node (lf 29140078338053) (lf 8264979109117012951084) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940561512800755716) (lf 9150593972437638709312) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369781412) (lf 1130517868430622782) (lf 15369781412) (lf 15369781412)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 864793387331960843) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 900818888634728500) (lf 103915460010125) (lf 103915460010125)) (node (lf 14631395522) (lf 9150611998930776129622) (lf 14631395522) (lf 14631395522)) (node (lf 8121147447) (lf 828752500785184780) (lf 8121147447) (lf 8121147447))) (node (node (lf 3556974613) (lf 7527046284777389129752) (lf 3556974613) (lf 3556974613)) (node (lf 11437512784544503578646) (lf 8265060179407863906358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376054855) (lf 1130511268005314572) (lf 6376054855) (lf 6376054855)) (node (lf 3293443) (lf 999887085186564128) (lf 3293443) (lf 3293443))) (node (node (lf 2214813709) (lf 8412634115505134338072) (lf 2214813709) (lf 2214813709)) (node (lf 12953575611) (lf 981886980462428218) (lf 12953575611) (lf 12953575611)) (node (lf 12913288357932669026382) (lf 138001058660388) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3522871)) (node (node (lf 15369281669) (lf 8412616112101741101100) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 9150503904843137646664) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 1130534361910591562) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 105560230330375) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 981883681927544884) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 1117012562409242714) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 7305766418486741418004) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044238822162438) (lf 8412526029114077249560) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719513) (lf 8412724203990356328502) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 1130517865612050452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211535) (lf 7453340380972290916390) (lf 3211535) (lf 3211535))) (node (node (lf 1826967) (lf 9371927857734559154200) (lf 1826967) (lf 1826967)) (node (lf 106115691389105) (lf 7527172407557188288576) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1130525563401519142) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 127005875298467) (lf 9150548925446248644652) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200129735) (lf 8486511190180933402696) (lf 126458200129735) (lf 126458200129735)) (node (lf 61030076604459) (lf 675614717875765256) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)))) (node (node (node (node (lf 548869) (lf 819749693805658123) (lf 548869) (lf 548869)) (node (lf 58827026571307) (lf 8264961099116549947444) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874249) (lf 8412697194487219961932) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248690353) (lf 855785093397463048) (lf 17248690353) (lf 17248690353))) (node (node (lf 112161729912964) (lf 1008926169741606919) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170915) (lf 7527109351664846848054) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556937) (lf 1144050653250650218) (lf 123709085556937) (lf 123709085556937)) (node (lf 2089087) (lf 747682207518474266) (lf 2089087) (lf 2089087))) (node (node (lf 2214797333) (lf 7896044216647034552344) (lf 2214797333) (lf 2214797333)) (node (lf 103916399583387) (lf 864793390150582330) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905947) (lf 1130494776270176282) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 891817186803892286) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 6863008545114027376684) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8486466149786613104704) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 138000521297968) (lf 15369789635) (lf 15369789635)) (lf 3277145))) (node (node (node (lf 1089541) (lf 981883680853491723) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 8265006135112823734324) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 8412697199984778100822) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 909801898499457032) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1144039658134208523) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 864791191127326774) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569923) (lf 1130525561388253192) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 7231979448788838760480) (lf 2105593) (lf 2105593))) (node (node (lf 828750302635278472) (lf 7527172385566955733016) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356244535) (lf 918836585679126586) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 138001058627616) (lf 1843421) (lf 1843421)) (lf 3244337)) (node (node (lf 10773348923200854310916) (lf 7379562415175108132908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931139) (lf 9150611986836148224064) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616135) (lf 1130512371275055172) (lf 61029942616135) (lf 61029942616135)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 1026922976333217803) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 8265060178308352278580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921869) (lf 1117010363385987158) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 765688909446594572) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516071190661) (lf 8412490000317058220056) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 9371864823832450269238) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470487) (lf 1130525561656688652) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 156132798840852) (lf 9371864807339775852568) (lf 156132798840852) (lf 156132798840852)) (node (lf 17114341567) (lf 8486511182484352008250) (lf 17114341567) (lf 17114341567)) (node (lf 15101321435) (lf 1130514568150859812) (lf 15101321435) (lf 15101321435)) (lf 3473723)) (node (node (lf 125906229436549) (lf 7896125292435443646508) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 8412679177889687191624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 138003608305758) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627))) (node (node (node (lf 13490004101) (lf 1008916274136809479) (lf 13490004101) (lf 13490004101)) (node (lf 1369129474381430828) (lf 8486511179185817124916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436465227) (lf 1026943867457142880) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 7010483406417541988374) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282175639) (lf 9371756720948718764056) (lf 12282175639) (lf 12282175639)) (node (lf 12953526453) (lf 9371954895824997842998) (lf 12953526453) (lf 12953526453)) (node (lf 8120967255) (lf 1130491477466808342) (lf 8120967255) (lf 8120967255)) (node (lf 3326223) (lf 909820590197129258) (lf 3326223) (lf 3326223))) (node (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 141300197695665) (lf 8412616123096857378880) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212065) (lf 138001058709546) (lf 123710025212065) (lf 123710025212065)) (lf 3342661)) (node (node (lf 11208532105) (lf 9371927868729675431980) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 8486529204579442917448) (lf 57729259987013) (lf 57729259987013)) (node (lf 876589) (lf 693629116385280008) (lf 876589) (lf 876589)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 1008900880973791243) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 9371765743541136310324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 8412724216084984234060) (lf 114912455614601) (lf 114912455614601)) (node (lf 140753461969072) (lf 101164197412872) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 647215) (lf 119853881704459) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 1130488177992351752) (lf 123159329734856) (lf 123159329734856)) (node (lf 1720444884563509310) (lf 101165405372442) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84122774184073) (lf 9150422813661565763608) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 7896107285733515526202) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224209946) (lf 1130507970409906202) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309861) (lf 891820485338775620) (lf 3309861) (lf 3309861))) (node (node (lf 11476983971) (lf 8043600165833586163756) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8265123235300205346880) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 138002266783818) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 1144013269854748683) (lf 4630585349) (lf 4630585349)) (node (lf 3288703013) (lf 9150449850652492824628) (lf 3288703013) (lf 3288703013)) (node (lf 99740291179273090748661770) (lf 9371927891819419615318) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 5903633720499123699724) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 136347495776267) (lf 5570224147) (lf 5570224147)) (node (lf 846777897163456660) (lf 8043681236124437119030) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14765670596) (lf 1130488178260787212) (lf 14765670596) (lf 14765670596)) (node (lf 2105537) (lf 8191210140623480274976) (lf 2105537) (lf 2105537))) (node (node (lf 6107127827) (lf 8412616101106624823320) (lf 6107127827) (lf 6107127827)) (node (lf 34638576148527) (lf 8265105217603160948794) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 1130514567882424352) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 99517413499043) (lf 8265006130714777223212) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 1144019866924957760) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 1130514570432561222) (lf 61029808136231) (lf 61029808136231)) (lf 3424615))) (node (node (node (lf 73735) (lf 1116994970222805003) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 8043744285419708792884) (lf 4228259887) (lf 4228259887)) (node (lf 5436448781) (lf 8486511200076538052698) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 7231979437793722482700) (lf 16712130791) (lf 16712130791))) (node (node (lf 810731505810817156) (lf 9371720692151699734552) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 963870382929657910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1130491477332590612) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 882806693175001126) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 8486466127796380549144) (lf 1319067) (lf 1319067)) (node (lf 17114325175) (lf 1026922976736215098) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 1130496976098770982) (lf 140202699612375) (lf 140202699612375)) (lf 3244351)) (node (node (lf 10846928735012479320070) (lf 8486421102795223040044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 9371909869724328706120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 6493884492663606050824) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))) (node (node (node (lf 221195) (lf 109958276907015) (lf 221195) (lf 221195)) (node (lf 1369129474381414416) (lf 8486529193584326639668) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5302214727) (lf 1117015860944126048) (lf 5302214727) (lf 5302214727)) (node (lf 16712122552) (lf 7453277321781414592534) (lf 16712122552) (lf 16712122552))) (node (node (lf 14429642899) (lf 7527091320773662916632) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 1035927976967716918) (lf 12953526425) (lf 12953526425)) (node (lf 8120885273) (lf 1130500273559961622) (lf 8120885273) (lf 8120885273)) (node (lf 3277079) (lf 891817192172601406) (lf 3277079) (lf 3277079))) (node (node (lf 6510092321) (lf 9150611964845915668504) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933595480224) (lf 9371846814931498893376) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345375905) (lf 1130514568553513002) (lf 141302345375905) (lf 141302345375905)) (lf 3260743)) (node (node (lf 12416589989) (lf 9371954890327439704108) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 1035937872572366920) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7010483398720960593928) (lf 1957999) (lf 1957999)) (lf 810731499300257799)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565113888779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544125602) (lf 8264979113515059462196) (lf 11544125602) (lf 11544125602)) (node (lf 936859236700815496) (lf 8486529206778466173004) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974899) (lf 7674701293364533772296) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1035951066443415563) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 9371783759039157452854) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1130496974085505032) (lf 6107586627) (lf 6107586627)) (node (lf 9445881521099734106334) (lf 7010510433512864399392) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88520954912905) (lf 7896071238244798824472) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559227) (lf 8486403096093294919738) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 1130517866014703642) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 936857581124190278) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 7084387488397454164012) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 9371927879724791709760) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 138004682702958) (lf 57731139018789) (lf 57731139018789)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 1026920777309929483) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 8043681235024925491252) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860459299010) (lf 9150593984532266614870) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023543) (lf 6125039685380314759180) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 6715389545532692463640) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 14765555860) (lf 1130496974353940492) (lf 14765555860) (lf 14765555860)) (node (lf 3195139) (lf 7674737335355692335136) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 9371846792941266337816) (lf 14698373275) (lf 14698373275)) (node (lf 11732417495893935570990) (lf 9371909862027747311674) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 69825364451415) (lf 1130534359092019232) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 11611185285) (lf 7527172396562072010796) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 8265060189303468556360) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 1130534361642156102) (lf 131407143526599) (lf 131407143526599)) (lf 3457387))) (node (node (node (lf 1122313) (lf 981890277923356683) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 963869283418030132) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 1026940568922259546) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783959) (lf 7010438369321756573716) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632912558071889926) (lf 7527082313574408159256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639157) (lf 8486484158687564480566) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1130500273425743892) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 8265123213309972791320) (lf 1269911) (lf 1269911)) (node (lf 1441187619047604256) (lf 9371981919621785370682) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621479638) (lf 1130511269750145062) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408193)) (node (node (lf 88859811120685952352403462) (lf 8265105209906579554348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 981894677043822664) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960547) (lf 5903633718300100444168) (lf 7449960547) (lf 7449960547)) (lf 3506553))) (node (node (node (lf 3020038157) (lf 112157300195339) (lf 3020038157) (lf 3020038157)) (node (lf 1581233) (lf 1035926877456089140) (lf 1581233) (lf 1581233)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 855766399552307222) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 8412535036313332006936) (lf 1253401) (lf 1253401)) (node (lf 9150449853405433594008) (lf 9372062982216054931510) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8120770585) (lf 1130512368188047382) (lf 8120770585) (lf 8120770585)) (node (lf 3244315) (lf 891820490707484740) (lf 3244315) (lf 3244315))) (node (node (lf 15100813465) (lf 1143997876692402200) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 8412634137495366893632) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 1130534359763107882) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195211)) (node (node (lf 828759099600830600) (lf 9371972904725949218860) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436416069) (lf 9372062992111659581512) (lf 5436416069) (lf 5436416069)) (node (lf 69826438324271) (lf 7674566185375712411656) (lf 69826438324271) (lf 69826438324271)) (lf 900803493189844999))))) (node (node (node (node (node (lf 90117) (lf 1116976278524854283) (lf 90117) (lf 90117)) (node (lf 101166882259080) (lf 9372062976718496792620) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259970569) (lf 9150548943038434689100) (lf 57729259970569) (lf 57729259970569)) (node (lf 17047609574) (lf 7010555456314998652936) (lf 17047609574) (lf 17047609574))) (node (node (lf 13691363460) (lf 117654858416139) (lf 13691363460) (lf 13691363460)) (node (lf 3959840787) (lf 9372062981116543303732) (lf 3959840787) (lf 3959840787)) (node (lf 12396576851988690042896) (lf 1117019159479009382) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 828752501724708890) (lf 2105533) (lf 2105533))) (node (node (lf 2214797335) (lf 7084387477402337886232) (lf 2214797335) (lf 2214797335)) (node (lf 1414164371814629402) (lf 8265006138411358617658) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449786056728) (lf 1130534358420930582) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3490077) (lf 7305793463174249873470) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 8264952087519248678956) (lf 2617548835) (lf 2617548835)) (node (lf 6644392003) (lf 8043744292016778559552) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 1130514568956166192) (lf 7181475939) (lf 7181475939)) (lf 3408215))) (node (node (node (lf 1597587) (lf 864790088797028363) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 7527136372163099492404) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 9150621000632472748108) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056439) (lf 882780300735184904) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 125351439925259) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 8265006136212335362102) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 1130512367248523272) (lf 14698602707) (lf 14698602707)) (node (lf 2105599) (lf 936849888300892192) (lf 2105599) (lf 2105599))) (node (node (lf 720660063086346376) (lf 864774698452910104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058221) (lf 8043699252721969889338) (lf 12685058221) (lf 12685058221)) (node (lf 15101305051) (lf 1130494776672829472) (lf 15101305051) (lf 15101305051)) (lf 3309867)) (node (node (lf 55528894341157) (lf 8486340038001930223660) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 9371954901322555981888) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909249589412) (lf 1130525565012131902) (lf 125909249589412) (lf 125909249589412)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 918836583665713163) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123812) (lf 9150485879449511854132) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1679437) (lf 9371972927815693402198) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 6494001588452941152268) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512780695877238806) (lf 8412634131997808754742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7986733143) (lf 1130512367516958732) (lf 7986733143) (lf 7986733143)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 1812111373) (lf 8486421091800106762264) (lf 1812111373) (lf 1812111373)) (node (lf 140200686117051) (lf 9150566947541339553850) (lf 140200686117051) (lf 140200686117051)) (node (lf 12913288357382577635406) (lf 1130507971080994852) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3359035)) (node (node (lf 99517413499013) (lf 900814490588217388) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1130525566220091472) (lf 135805189808295) (lf 135805189808295)) (lf 3482023))) (node (node (node (lf 9740205143287027277830) (lf 105560230330379) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416622125) (lf 9150566944242804670516) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989769868) (lf 1144034160576118874) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9372063017957162926262) (lf 693636812966674454) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10268893331) (lf 8486313005409049673752) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 8486511180285328752694) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 1130525562193559572) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244303) (lf 909818391173873702) (lf 3244303) (lf 3244303))) (node (node (lf 1827007) (lf 8412724187497681911832) (lf 1827007) (lf 1827007)) (node (lf 106115691323553) (lf 7896107289032050409536) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510223393) (lf 137999850209318) (lf 6510223393) (lf 6510223393)) (lf 3178821)) (node (node (lf 126456052375714) (lf 8412697176895033917484) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200121538) (lf 1008916274808094792) (lf 126458200121538) (lf 126458200121538)) (node (lf 13355938164155175485482) (lf 5903651732698609958920) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359103)))) (node (node (node (node (lf 286727) (lf 837764092583575559) (lf 286727) (lf 286727)) (node (lf 58827831877675) (lf 8412535051706494795828) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028745) (lf 981896876067078220) (lf 7047028745) (lf 7047028745)) (node (lf 17181819088) (lf 882806691161735176) (lf 17181819088) (lf 17181819088))) (node (node (lf 139271) (lf 1008926169741606923) (lf 139271) (lf 139271)) (node (lf 12148170899) (lf 7896044233139708969014) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 1130480481410842632) (lf 14027432137) (lf 14027432137)) (node (lf 69826438225983) (lf 7010555466210603302938) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677893641) (lf 8264979098121896673304) (lf 1677893641) (lf 1677893641)) (node (lf 105015911276715) (lf 9150449853951027707962) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 8191291221909447508030) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 7084369473998944649260) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 963875880487796800) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130534360165761072) (lf 15369789603) (lf 15369789603)) (lf 3293529))) (node (node (node (lf 872488965) (lf 1026919677798285323) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 8412580087702768582708) (lf 3020251173) (lf 3020251173)) (node (lf 58829979639883) (lf 8486484176279750525014) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 936823496263729160) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 126450951569419) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163571348) (lf 9150449851752004452406) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569875) (lf 137997836943368) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 7305766425083811184672) (lf 17249018081) (lf 17249018081))) (node (node (lf 828750302635262088) (lf 7896107267041817853976) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356244527) (lf 9150503897146556252218) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 1130507970812559392) (lf 15101305037) (lf 15101305037)) (lf 3260721)) (node (node (lf 11611185315) (lf 7527136367765052981292) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 9371972915721065496640) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1130517868833275972) (lf 61029942616103) (lf 61029942616103)) (lf 3391845))) (node (node (node (lf 11074183301) (lf 1035930175722176523) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 8412634130898297126964) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 1144031961552863318) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 7010555458514021908492) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876933) (lf 8486276976612030644248) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 8043744286519220420662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 137998105378828) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 7231916401692590342182) (lf 3383707) (lf 3383707))) (node (node (lf 156132798840844) (lf 8043744270026546003992) (lf 156132798840844) (lf 156132798840844)) (node (lf 12819325111) (lf 1008908578226700346) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862871) (lf 1130517866685792292) (lf 140202833862871) (lf 140202833862871)) (lf 3506491)) (node (node (lf 8412526040113556504708) (lf 8043699245025388494892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8486466154184659615816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 1130534363252768862) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539315))) (node (node (node (lf 13490135177) (lf 1026930672914726919) (lf 13490135177) (lf 13490135177)) (node (lf 1369121227842879504) (lf 1008905279691817012) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436465223) (lf 9150612004428334268512) (lf 5436465223) (lf 5436465223)) (node (lf 17181909238) (lf 720658410730946582) (lf 17181909238) (lf 17181909238))) (node (node (lf 14429659287) (lf 6863008534118911098904) (lf 14429659287) (lf 14429659287)) (node (lf 106115288703129) (lf 1026920777712959542) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510272537) (lf 1130493676490096662) (lf 6510272537) (lf 6510272537)) (node (lf 3162391) (lf 101166881767472) (lf 3162391) (lf 3162391))) (node (node (lf 6509830169) (lf 9371954879332323426328) (lf 6509830169) (lf 6509830169)) (node (lf 7121298999747529801888) (lf 8486403099391829803072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025113761) (lf 1130507971483648042) (lf 123710025113761) (lf 123710025113761)) (lf 3162439)) (node (node (lf 12416589991) (lf 8412724198492798189612) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 1026930673317609544) (lf 40136939708425) (lf 40136939708425)) (node (lf 827469) (lf 6125039683181291503624) (lf 827469) (lf 827469)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 1026915279751708679) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 7084387492795500675124) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 8486511192379956658252) (lf 114912455598217) (lf 114912455598217)) (node (lf 17181573296) (lf 7231979435594699227144) (lf 17181573296) (lf 17181573296))) (node (node (lf 9961593105863934033926) (lf 1117012562409111563) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 8191210137324945391642) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462613) (lf 9371783742546483036184) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 8043681238323460374586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558295504352788506) (lf 1130511268944838682) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 936856481612562500) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 8412535047308448284716) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 138002669437008) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 837769590141796363) (lf 2483134469) (lf 2483134469)) (node (lf 3288702989) (lf 9371810779537410097204) (lf 3288702989) (lf 3288702989)) (node (lf 99740291233317385855918090) (lf 8412724221582542372950) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 6493929530858903093260) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 139646433312779) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 14765670548) (lf 1130491476795719692) (lf 14765670548) (lf 14765670548)) (node (lf 17248821441) (lf 855771897110446112) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107389979) (lf 8486403077401597247512) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705591) (lf 8412679170193105797178) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 1130517866417356832) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 125905692565667) (lf 8412580083304722071596) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342661) (lf 9372062987713613070400) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 1130517868967493702) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383))) (node (node (node (lf 188423) (lf 1144016568389681163) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 8265105214304626065460) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1008926170412744794) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130775) (lf 891789699013197836) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 6862999526919656341528) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9371909859828724056118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1130493676355878932) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 891813892429758502) (lf 3260681) (lf 3260681))) (node (node (lf 1319063) (lf 963853890255241240) (lf 1319063) (lf 1319063)) (node (lf 1144019871287689398) (lf 9150611983537613340730) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14967070935) (lf 1130500274633703462) (lf 14967070935) (lf 14967070935)) (lf 3277119)) (node (node (lf 10847144907794593103878) (lf 918828889097732140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497987) (lf 8265123239698251857992) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273498697) (lf 7010393326728413020168) (lf 57731273498697) (lf 57731273498697)) (lf 3424633))) (node (node (node (lf 352267) (lf 1008918473160097803) (lf 352267) (lf 352267)) (node (lf 12953460909) (lf 1026919678201331764) (lf 12953460909) (lf 12953460909)) (node (lf 6375989323) (lf 1144037459111002208) (lf 6375989323) (lf 6375989323)) (node (lf 17181909176) (lf 101165136936982) (lf 17181909176) (lf 17181909176))) (node (node (lf 118209782145171) (lf 7896026202248525037592) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 9371981917422762115126) (lf 16711688377) (lf 16711688377)) (node (lf 8120967241) (lf 138001058545686) (lf 8120967241) (lf 8120967241)) (node (lf 3293463) (lf 909831590682116158) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 9371972893730832941080) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 7896125303430559924288) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564942032) (lf 1130517867088445482) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511)) (node (node (lf 11879620745) (lf 8486529189186280128556) (lf 11879620745) (lf 11879620745)) (node (lf 7047028807) (lf 9371981927318366765128) (lf 7047028807) (lf 7047028807)) (node (lf 69826438324327) (lf 7231844327605877866504) (lf 69826438324327) (lf 69826438324327)) (lf 810731499300257803)))) (node (node (node (node (lf 1204357) (lf 1116987273641295883) (lf 1204357) (lf 1204357)) (node (lf 12483657899) (lf 8412553066105004310580) (lf 12483657899) (lf 12483657899)) (node (lf 110514207752328) (lf 1026932872340865100) (lf 110514207752328) (lf 110514207752328)) (node (lf 811091) (lf 8191210127429340741640) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 123152416636939) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856932) (lf 7379562420672666271798) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761491) (lf 1130500272620437512) (lf 1761491) (lf 1761491)) (node (lf 9445881521099734106302) (lf 855785095008075808) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715631349909) (lf 8043645190834743672856) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685107381) (lf 900822187169611834) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 1130525562596212762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 999907975907491910) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 7379535393577343860780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755778) (lf 8412724209487914467392) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13134550210374361710628) (lf 1130511271360757822) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3244383))) (node (node (node (lf 4630814725) (lf 1035927976698888203) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 8265042163909842763828) (lf 95119232770189) (lf 95119232770189)) (node (lf 13691871426) (lf 9371954913417183887446) (lf 13691871426) (lf 13691871426)) (node (lf 8523817079) (lf 6493974566855176880140) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 6862963498122637312024) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161687) (lf 9371846809433940754486) (lf 65425170161687) (lf 65425170161687)) (node (lf 1761367) (lf 1130500272888872972) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 891800694129475616) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 7896125281440327368728) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719620923932718) (lf 8265123232001670463546) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 69825364451407) (lf 1130494776941264932) (lf 69825364451407) (lf 69825364451407)) (lf 3408183)) (node (node (lf 15369347237) (lf 7896107278036934131756) (lf 15369347237) (lf 15369347237)) (node (lf 15369609413) (lf 8412634141893413404744) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526567) (lf 1130517869235929162) (lf 131407143526567) (lf 131407143526567)) (lf 3506539))) (node (node (node (lf 9739988966106397196292) (lf 1008911876090232843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 9371909858729212428340) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301325) (lf 9150612001129799385178) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114783927) (lf 828747003763834900) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777027746147745798) (lf 7896017195049270280216) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107974297) (lf 981884781439172662) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951430) (lf 1130507970007253012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 101166210678822) (lf 3195149) (lf 3195149))) (node (node (lf 1564827) (lf 8412697165899917639704) (lf 1564827) (lf 1564827)) (node (lf 175926223028272) (lf 1116994970223198266) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 12282290339) (lf 8412679162496524402732) (lf 12282290339) (lf 12282290339)) (node (lf 117661167575234) (lf 9150566955237920948296) (lf 117661167575234) (lf 117661167575234)) (node (lf 7449960523) (lf 6493929528659879837704) (lf 7449960523) (lf 7449960523)) (lf 3539321))) (node (node (node (lf 5167751181) (lf 1117004865827602443) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 9150620987438333214772) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 9371981942711529554020) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 891795196571336726) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768341) (lf 8486322012608304431128) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 1549304248956272712) (lf 1130514567211335702) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3375389) (lf 936857586492899398) (lf 3375389) (lf 3375389))) (node (node (lf 15101075617) (lf 9372062965723380514840) (lf 15101075617) (lf 15101075617)) (node (lf 5033730115) (lf 8486421113790339317824) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564843680) (lf 138001058758704) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178833)) (node (node (lf 101166882275492) (lf 1035922479409578028) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874309) (lf 8265105227498765598796) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 720650714149552136) (lf 69826438291535) (lf 69826438291535)) (lf 900803493189845003))))) (node (node (node (node (node (lf 155653) (lf 1143997876691730443) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 7084369478396991160372) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 9371909871923351961676) (lf 7047094345) (lf 7047094345)) (node (lf 17248936145) (lf 7231916385199915925512) (lf 17248936145) (lf 17248936145))) (node (node (lf 112161729912964) (lf 1117010363385823243) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282405043) (lf 7084387493895012302902) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292496) (lf 1144040757645885542) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 828753601236353050) (lf 1810621) (lf 1810621))) (node (node (lf 1677910025) (lf 7379535382582227583000) (lf 1677910025) (lf 1677910025)) (node (lf 1414164371814563866) (lf 8412580091001303466042) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1549304248956157976) (lf 1130491477735243802) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3522845) (lf 7674737351848366751806) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 8412526040109193527340) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 8265105220901695832128) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 1130517867491098672) (lf 7181492323) (lf 7181492323)) (lf 3178841))) (node (node (node (lf 1597603) (lf 900818886352863243) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 7896071253637961613364) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174317131) (lf 1117004865827848268) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023651) (lf 7674737322161552801800) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 1117018059967332359) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 8412580088802280210486) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 1130514566271811592) (lf 14430134467) (lf 14430134467)) (node (lf 17249067233) (lf 999900283084193824) (lf 17249067233) (lf 17249067233))) (node (node (lf 828750302635278484) (lf 9150449835259330035736) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864795044787683500) (lf 8265060181606887161914) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1810651) (lf 1130496975696117792) (lf 1810651) (lf 1810651)) (lf 3178801)) (node (node (lf 55528894275589) (lf 837764095804915756) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495683) (lf 8486529200181396406336) (lf 13490495683) (lf 13490495683)) (node (lf 15369535652) (lf 138001460822078) (lf 15369535652) (lf 15369535652)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 963872580610506763) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 7896125296833490157620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 1035945569153761366) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 828753600296828940) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876947) (lf 8043555118842196099096) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 918834386655871030) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054807) (lf 1130514566540247052) (lf 6376054807) (lf 6376054807)) (node (lf 3350935) (lf 101166076461092) (lf 3350935) (lf 3350935))) (node (node (lf 2214764557) (lf 918817893981454360) (lf 2214764557) (lf 2214764557)) (node (lf 12953575607) (lf 9371927876426256826426) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195735) (lf 1130511269615927332) (lf 123710025195735) (lf 123710025195735)) (lf 3391803)) (node (node (lf 125906229502117) (lf 9150485875051465343020) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8043744296414825070664) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 138002668781648) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091))) (node (node (node (lf 10268778629) (lf 1116998268757737483) (lf 10268778629) (lf 10268778629)) (node (lf 35737416605713) (lf 9371927873127721943092) (lf 35737416605713) (lf 35737416605713)) (node (lf 990904631520952460) (lf 9372063002007264231514) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 6493974572352735019030) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 810731502924365848) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 1008906379203444790) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1130534358286712852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 999890383721447462) (lf 3260687) (lf 3260687))) (node (node (lf 999903581619568790) (lf 8486511163792654336024) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115557171377) (lf 8043681241621995257920) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 1130534359494672422) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195205)) (node (node (lf 11879637157) (lf 981879283881033772) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 828747002958528520) (lf 876645) (lf 876645)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 837764092583575563) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 819754095341912116) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 9150566957436944203852) (lf 114912455614661) (lf 114912455614661)) (node (lf 17181819056) (lf 891813890416492552) (lf 17181819056) (lf 17181819056))) (node (node (lf 385041) (lf 1026940568519524363) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 15101206733) (lf 1130484879457419272) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884563640414) (lf 891813891624452122) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214797321) (lf 8412553050711841521688) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 9371810782835944980538) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 1130500273828397082) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 999903577860980798) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 7379517379178834346028) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9150548936441364922432) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 138001461477438) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 1409359877) (lf 1035926877187244043) (lf 1409359877) (lf 1409359877)) (node (lf 3020251149) (lf 8486367063997741006900) (lf 3020251149) (lf 3020251149)) (node (lf 58829979607107) (lf 981902373625217110) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 999873891047030792) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 1117019159478976523) (lf 5570207763) (lf 5570207763)) (node (lf 828761849185206420) (lf 7527172402059630149686) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14161584277) (lf 1130534357481406472) (lf 14161584277) (lf 14161584277)) (node (lf 17249018049) (lf 7453340377673756033056) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 8043681219631762702360) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 9371864826031473524794) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810637) (lf 1130511269347491872) (lf 1810637) (lf 1810637)) (lf 3309873)) (node (node (lf 12148056227) (lf 7896071249239915102252) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 9371981922920320254016) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 1130525565414785092) (lf 57731273252903) (lf 57731273252903)) (lf 3359079))) (node (node (node (lf 13221666949) (lf 102261695397895) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 918833287144243252) (lf 3288719403) (lf 3288719403)) (node (lf 5167996941) (lf 9372062999808240975958) (lf 5167996941) (lf 5167996941)) (node (lf 7986667575) (lf 999900281742016524) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 774702705905336344) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 8265105215404137693238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 1130534357749841932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7453277330577507614758) (lf 3178761) (lf 3178761))) (node (node (lf 156132396138508) (lf 8265105198911463276568) (lf 156132396138508) (lf 156132396138508)) (node (lf 140200551866551) (lf 9150593969139103825978) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321431) (lf 1130525563267301412) (lf 15101321431) (lf 15101321431)) (lf 3522875)) (node (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 963880278534307912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 138004682096744) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619))) (node (node (node (lf 109961364447364) (lf 1026930672914726923) (lf 109961364447364) (lf 109961364447364)) (node (lf 11215908654132681342992) (lf 9150593965840568942644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 9371972933313251541088) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477880) (lf 828753600967917590) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 118209782161559) (lf 7084369463003828371480) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9150611981338590085174) (lf 12416622745) (lf 12416622745)) (node (lf 8120885321) (lf 1130494776001740822) (lf 8120885321) (lf 8120885321)) (node (lf 3211543) (lf 7231979457584931782704) (lf 3211543) (lf 3211543))) (node (node (lf 4362346513) (lf 8486529178191163850776) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545776) (lf 900825485704495168) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490593) (lf 1130511270018580522) (lf 141302345490593) (lf 141302345490593)) (lf 3211591)) (node (node (lf 11879637129) (lf 1008900881645305900) (lf 11879637129) (lf 11879637129)) (node (lf 5436416071) (lf 9150611991234194735176) (lf 5436416071) (lf 5436416071)) (node (lf 827437) (lf 6493974564656153624584) (lf 827437) (lf 827437)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 1026915279751708683) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 7379535397975390371892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792580) (lf 1008918473831350348) (lf 114362699792580) (lf 114362699792580)) (node (lf 974947) (lf 7305766411889671651336) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1144034160575987723) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 837769593363054646) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388927) (lf 891797395594592282) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88520954929289) (lf 7379562404179991855128) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224218816401005428890) (lf 8265042167208377647162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765570287405265141786) (lf 1130512368456482842) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 999906876395864132) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 819749697295401004) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 981890278997311552) (lf 15235375299) (lf 15235375299)) (node (lf 6778806309) (lf 138003608961118) (lf 6778806309) (lf 6778806309)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 864791188308672523) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 7527172400960118521908) (lf 3020201997) (lf 3020201997)) (node (lf 99740291233317385788735498) (lf 8486511197877514797142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 828747003226963980) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1144050653250650123) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 8412616117599299239990) (lf 34638307680279) (lf 34638307680279)) (node (lf 14094467220) (lf 1130493675819008012) (lf 14094467220) (lf 14094467220)) (node (lf 3162371) (lf 7305793446681575456800) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426299748362) (lf 900803495471939608) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823216705583) (lf 8486466146488078221370) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 1130525562998865952) (lf 69825498701911) (lf 69825498701911)) (lf 3506485)) (node (node (lf 125906229436579) (lf 864785693569187884) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 7896125307828606435400) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798886) (lf 1130525565549002822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539303))) (node (node (node (lf 319495) (lf 918839882200645643) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8412679166894570913844) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 9150593986731289870426) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 909804097522712588) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 7084360455804573614104) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 909828290939273254) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 9150548914451132366872) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 9371972912422530613306) (lf 1581121) (lf 1581121)) (node (lf 17114587355) (lf 138001058676774) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 10847144912192639614982) (lf 9150503889449974857772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007083520195) (lf 8412697192288196706376) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755017) (lf 828743704423596040) (lf 66527500755017) (lf 66527500755017)) (lf 3449251))) (node (node (node (lf 614411) (lf 1026932871938015243) (lf 614411) (lf 614411)) (node (lf 1450157) (lf 9150611980239078457396) (lf 1450157) (lf 1450157)) (node (lf 7449731147) (lf 9372063005305799114848) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 7305766419586253045782) (lf 2089211) (lf 2089211))) (node (node (lf 14429905047) (lf 8043600154838469885976) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184537) (lf 1116992771199942710) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510157849) (lf 1130507970141470742) (lf 6510157849) (lf 6510157849)) (node (lf 3326231) (lf 936853188446388286) (lf 3326231) (lf 3326231))) (node (node (lf 10625756967207516176400) (lf 9371981900930087698456) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 9445602263833815416992) (lf 8043699256020504772672) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1013431976714698912) (lf 1130525563669954602) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342663)) (node (node (lf 12416491657) (lf 1026915280154820652) (lf 12416491657) (lf 12416491657)) (node (lf 4899528713) (lf 1117002666804592712) (lf 4899528713) (lf 4899528713)) (node (lf 61030076833871) (lf 7305631303900850290696) (lf 61030076833871) (lf 61030076833871)) (lf 837753097467133963)))) (node (node (node (node (lf 1335429) (lf 1144008871808172043) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 837768493851426868) (lf 102266125508770) (lf 102266125508770)) (node (lf 114362699792520) (lf 9150611993433217990732) (lf 114362699792520) (lf 114362699792520)) (node (lf 811059) (lf 855758702970912776) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1117015860944044043) (lf 2214731785) (lf 2214731785)) (node (lf 169328347856916) (lf 7527136373262611120182) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794259) (lf 138001058430984) (lf 1794259) (lf 1794259)) (node (lf 9445881521099733975230) (lf 882806692772347936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101715094446217) (lf 8265006119719660945432) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 137999044902938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162411) (lf 8781650087062056714310) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 7527109346167288709164) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 8486511185782886891584) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 125909316706469) (lf 1130512370872401982) (lf 125909316706469) (lf 125909316706469)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 1116992771199516683) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 8412616116499787612212) (lf 103915728511141) (lf 103915728511141)) (node (lf 14631403723) (lf 8486529212276024311894) (lf 14631403723) (lf 14631403723)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 7084324427007554584600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 7896125297933001785398) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151175) (lf 138001058463756) (lf 5839151175) (lf 5839151175)) (node (lf 3252619) (lf 909815092638990368) (lf 3252619) (lf 3252619))) (node (node (lf 119859250946194) (lf 8043699234030272217112) (lf 119859250946194) (lf 119859250946194)) (node (lf 11732696719620923899950) (lf 8412697184591615311930) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69825364418639) (lf 1130496975964553252) (lf 69825364418639) (lf 69825364418639)) (lf 3424567)) (node (node (lf 12148056197) (lf 8043681230626878980140) (lf 12148056197) (lf 12148056197)) (node (lf 13758931077) (lf 8486421118188385828936) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 1130525565817438282) (lf 127008828350631) (lf 127008828350631)) (lf 3539307))) (node (node (node (lf 79791760533807327459983364) (lf 1026926274868150283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 8265123228703135580212) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 9371972930014716657754) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781975) (lf 828750302298767380) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238889312274) (lf 8043591147639215128600) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 136901614297269) (lf 9150566945342316298294) (lf 136901614297269) (lf 136901614297269)) (node (lf 999917328870719638) (lf 1130512368053829652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 1071957877524906022) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 981868288764755992) (lf 1826971) (lf 1826971)) (node (lf 175926223028256) (lf 1144016568390074426) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338129) (lf 1130514568285077542) (lf 6510338129) (lf 6510338129)) (lf 3506497)) (node (node (lf 15503515811) (lf 8486466138791496826924) (lf 15503515811) (lf 15503515811)) (node (lf 126457260597442) (lf 9371927884122838220872) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449960491) (lf 828744803935240200) (lf 7449960491) (lf 7449960491)) (lf 3187075))) (node (node (node (lf 81000834017446539126980612) (lf 1008923970718318603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 9371981916323250487348) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1117018059967381604) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 828750302701420570) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 819738702179123224) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 7527136375461634375738) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549291054145536024) (lf 1130517865746268182) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3391773) (lf 108864000032838) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454617) (lf 7379508371979579588652) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033746499) (lf 918839884214009920) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430625952) (lf 1130507971886301232) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211601)) (node (node (lf 96768164659336) (lf 9150620983040286703660) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 8412679180088710447180) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 6494001586253917896712) (lf 69826438291503) (lf 69826438291503)) (lf 1026904284635267083))))) (node (node (node (node (node (lf 286725) (lf 810742494416699403) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 8043600170231632674868) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416009) (lf 8265123241897275113548) (lf 5436416009) (lf 5436416009)) (node (lf 16040730801) (lf 7453277314084833198088) (lf 16040730801) (lf 16040730801))) (node (node (lf 13691617421) (lf 1144031961552699403) (lf 13691617421) (lf 13691617421)) (node (lf 12550840499) (lf 7379535399074901999670) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632502259728) (lf 9372063008604333998182) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754267373756) (lf 7010510430214329516058) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 18143619751945) (lf 7527109335172172431384) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 8486367067296275890234) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 1130493676758532122) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 8191246185913173721150) (lf 3178785) (lf 3178785))) (node (node (lf 2886000675) (lf 810742498040643628) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8412679173491640680512) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130525564072607792) (lf 15504023779) (lf 15504023779)) (lf 3227993))) (node (node (node (lf 106663500726404) (lf 963869282075574283) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288703019) (lf 8043645206227906461748) (lf 3288703019) (lf 3288703019)) (node (lf 50032947060803) (lf 1144026463994724428) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023635) (lf 891787499989942280) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1117018059967332363) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 8486367065097252634678) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1130517864806744072) (lf 14430134419) (lf 14430134419)) (node (lf 17249067201) (lf 101165808025632) (lf 17249067201) (lf 17249067201))) (node (node (lf 828746454143238280) (lf 9371810764144247308312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 8412634134196832010298) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1130500274231050272) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 10773132750418740527108) (lf 9371783753541599313964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 1026926275271098432) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1130534361105285182) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 981886979388424203) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 8043699249423435006004) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436448843) (lf 9371981935014948159574) (lf 5436448843) (lf 5436448843)) (node (lf 8523800631) (lf 7010510422517748121612) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147925139) (lf 8264916047727113371672) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 9150503894947532996662) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839052823) (lf 1130517865075179532) (lf 5839052823) (lf 5839052823)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888104259596) (lf 9150503878454858579992) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 140200686117047) (lf 8412724206189379584058) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862875) (lf 1130512369127571492) (lf 140202833862875) (lf 140202833862875)) (lf 3440955)) (node (node (lf 125905692565637) (lf 9371846803936382615596) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 8265105225299742343240) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 1130534362313244752) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859))) (node (node (node (lf 110511187370117) (lf 1144019866924613643) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215908654132681342992) (lf 8412724202890844700724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989720716) (lf 8486529217773582450784) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147497) (lf 828750302432985110) (lf 8121147497) (lf 8121147497))) (node (node (lf 118207768879251) (lf 9150395792063801491480) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614297241) (lf 9150593966940080570422) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510272585) (lf 1130488178931875862) (lf 6510272585) (lf 6510272585)) (node (lf 3293455) (lf 101166479114282) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 1008889886529028120) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 8265042170506912530496) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 1130500274902138922) (lf 123710025212113) (lf 123710025212113)) (lf 3227973)) (node (node (lf 12416508069) (lf 9150566939844758159404) (lf 12416508069) (lf 12416508069)) (node (lf 4899528773) (lf 9371954905720602493000) (lf 4899528773) (lf 4899528773)) (node (lf 876621) (lf 7010456377123196321800) (lf 876621) (lf 876621)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 864785690750451723) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 9150404814656219037748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 9371927886321861476428) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973613744) (lf 936849886690279432) (lf 15973613744) (lf 15973613744))) (node (node (lf 385031) (lf 1035947767908483083) (lf 385031) (lf 385031)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 15101206729) (lf 1130485978969063432) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884563640382) (lf 999900282681540634) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954929301) (lf 837753100688637976) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816351084699) (lf 7527172404258653405242) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 138001058578458) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 7674737355146901635140) (lf 3227941) (lf 3227941))) (node (node (lf 15235063971) (lf 7527091331768779194412) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9371909865326282195008) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 138001998348358) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 1116991671687872523) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 864790091615698996) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 9150566962934502342742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 828743704692031500) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 1144040757645852683) (lf 1812127763) (lf 1812127763)) (node (lf 846776247694688404) (lf 7896107283534492270646) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832672917) (lf 1130485979237498892) (lf 14832672917) (lf 14832672917)) (node (lf 2105569) (lf 7674701306558673305632) (lf 2105569) (lf 2105569))) (node (node (lf 3959644179) (lf 8265042148516679974936) (lf 3959644179) (lf 3959644179)) (node (lf 69823350956087) (lf 8043744288718243676218) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 1130512368859136032) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 15369281699) (lf 8043645201829859950636) (lf 15369281699) (lf 15369281699)) (node (lf 13758963909) (lf 1116998268758081600) (lf 13758963909) (lf 13758963909)) (node (lf 61029808365607) (lf 1130534361507938372) (lf 61029808365607) (lf 61029808365607)) (lf 3408231))) (node (node (node (lf 13221798021) (lf 102261695397899) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 9150503893848021368884) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 8412724223781565628506) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 101164465848332) (lf 17114800375) (lf 17114800375))) (node (node (lf 12147925125) (lf 9150359763266782461976) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 8412679167994082541622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1130485979774369812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 855785095410728998) (lf 3211529) (lf 3211529))) (node (node (lf 156132798791692) (lf 8412679151501408124952) (lf 156132798791692) (lf 156132798791692)) (node (lf 17114325179) (lf 9371954898024021098554) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 1130534359360454692) (lf 17114603743) (lf 17114603743)) (lf 3162431)) (node (node (lf 56628540137507) (lf 8412634126500250615852) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 9150548940839411433544) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 5903588682303826657288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 106507) (lf 1035937872303685643) (lf 106507) (lf 106507)) (node (lf 1369129474381430800) (lf 9371954894725486215220) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449747535) (lf 9371981940512506298464) (lf 7449747535) (lf 7449747535)) (node (lf 140754200477880) (lf 7231916392896497319958) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282159251) (lf 7379517368183718068248) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 9371972910223507357750) (lf 16711622837) (lf 16711622837)) (node (lf 5839069209) (lf 1130496975025029142) (lf 5839069209) (lf 5839069209)) (node (lf 3227927) (lf 7453340386469849055280) (lf 3227927) (lf 3227927))) (node (node (lf 6509830161) (lf 1026904285038542872) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 9150485886046581620800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709890896033) (lf 1130512369530224682) (lf 123709890896033) (lf 123709890896033)) (lf 3227975)) (node (node (lf 12416508041) (lf 9150593961442522431532) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 9371972920119112007752) (lf 57729796874311) (lf 57729796874311)) (node (lf 630829) (lf 828750301493461000) (lf 630829) (lf 630829)) (lf 774702701744422923)))) (node (node (node (node (lf 548899) (lf 1035922479140667403) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 7527109350565335220276) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 9371954907919625748556) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974931) (lf 7453340364479616499720) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1026943867054456843) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 9150422830154240180278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151171) (lf 1130494775062216712) (lf 5839151171) (lf 5839151171)) (node (lf 140203773386943) (lf 828753601639006240) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094462601) (lf 7527136356769936703512) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227823600260169882) (lf 8412616119798322495546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1130514567479771162) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 909835983359918150) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 9371765739143089799212) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 9150566950839874437184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258149) (lf 16845832296) (lf 7047258149) (lf 7047258149)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 1008906378532012043) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 7896107282434980642868) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1008923971389489238) (lf 120410282221763) (lf 120410282221763)) (node (lf 1126035161941164210) (lf 7453178237092054122508) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013707411) (lf 6641602569237720039448) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 900819988146356278) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960373522580) (lf 1130494775330652172) (lf 120960373522580) (lf 120960373522580)) (node (lf 3187075) (lf 882793494874718240) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 9150485864056349065240) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 963872581952913466) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 137999447556128) (lf 52232909938767) (lf 52232909938767)) (lf 3522869)) (node (node (lf 12148121765) (lf 9371810775139363586092) (lf 12148121765) (lf 12148121765)) (node (lf 13490495621) (lf 8043699260418551283784) (lf 13490495621) (lf 13490495621)) (node (lf 108203214755541699262988326) (lf 138001997692998) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3441003))) (node (node (node (lf 581639) (lf 963875879145439243) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 8486466143189543338036) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 9371954915616207143002) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 828744804740546580) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832446984211) (lf 7379508360984463310872) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 8412697182392592056374) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 1130496974890811412) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 936849888703545382) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 9371909843336049639448) (lf 1826977) (lf 1826977)) (node (lf 35738356162593) (lf 1035930175990972474) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587351) (lf 1130507971215212582) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 10847144912193109417990) (lf 9371864818334892130348) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 8486484168583169130568) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 7010429355525432049672) (lf 66527500738633) (lf 66527500738633)) (lf 3473785))) (node (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 9371972909123995729972) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 1035953265735155812) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 8191210135125922136086) (lf 2056411) (lf 2056411))) (node (node (lf 963870386017198226) (lf 8264961083723387158552) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622809) (lf 1144014369366818870) (lf 16711622809) (lf 16711622809)) (node (lf 8120967193) (lf 1130511268676403222) (lf 8120967193) (lf 8120967193)) (node (lf 3195163) (lf 104465953521726) (lf 3195163) (lf 3195163))) (node (node (lf 12953329817) (lf 1116976278525526040) (lf 12953329817) (lf 12953329817)) (node (lf 1597507) (lf 8265060184905422045248) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 138000118644778) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162443)) (node (node (lf 12416589961) (lf 9150611975841031946284) (lf 12416589961) (lf 12416589961)) (node (lf 57729259986953) (lf 1144024264971468872) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 7453205256490795139080) (lf 69826438324303) (lf 69826438324303)) (lf 864774695634010123)))) (node (node (node (node (lf 1597573) (lf 819754091852234763) (lf 1597573) (lf 1597573)) (node (lf 12483649698) (lf 9150422829054728552500) (lf 12483649698) (lf 12483649698)) (node (lf 114362699776136) (lf 9371972922318135263308) (lf 114362699776136) (lf 114362699776136)) (node (lf 679987) (lf 7305793433487435923464) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1144037459110920203) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 7896071254737473241142) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728707) (lf 1130507969201946632) (lf 1728707) (lf 1728707)) (node (lf 9445881521099197104318) (lf 891813892027105312) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101715631349897) (lf 8412580072309605793816) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559221) (lf 9371846811632964010042) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956933029609626) (lf 1130534358689366042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 1071978764487688286) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 8043618180232095678508) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940559313576148996) (lf 1008911876761583680) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369781444) (lf 1130514569895690302) (lf 15369781444) (lf 15369781444)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1144014369366392843) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 8486403092794760036404) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860459299010) (lf 1026938369899003990) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 7379472332187444281368) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 8043699250522946633782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151127) (lf 1130507969470382092) (lf 5839151127) (lf 5839151127)) (node (lf 3260675) (lf 936836690403262496) (lf 3260675) (lf 3260675))) (node (node (lf 2214813717) (lf 8265060162915189489688) (lf 2214813717) (lf 2214813717)) (node (lf 106115691405495) (lf 8486484160886587736122) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756520526) (lf 1130500274499485732) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3473719)) (node (node (lf 15369412773) (lf 8265042159511796252716) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 918844282260521032) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 138002266128458) (lf 135805726941351) (lf 135805726941351)) (lf 3211631))) (node (node (node (lf 9740205138888510980100) (lf 1035933474257109003) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 8412697181293080428596) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989769924) (lf 9371981937213971415130) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781943) (lf 828753600833699860) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238889312262) (lf 8264952076524132401176) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953526455) (lf 9371927874227233570870) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 1130514567077117972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 7231979452087373643814) (lf 3162383) (lf 3162383))) (node (node (lf 1564823) (lf 9150566928849641881624) (lf 1564823) (lf 1564823)) (node (lf 175926222913568) (lf 9372062984415078187066) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338081) (lf 1130517866820010022) (lf 6510338081) (lf 6510338081)) (lf 3522881)) (node (node (lf 15503646887) (lf 963864885371519020) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 8412724213885960978504) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7181262891) (lf 7010438362724686807048) (lf 7181262891) (lf 7181262891)) (lf 3219847))) (node (node (node (lf 112711552835717) (lf 1026938369496236043) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1116991671688314932) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 1144039658134257764) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056381) (lf 7305631313796454940698) (lf 2056381) (lf 2056381))) (node (node (lf 1677910037) (lf 9150404799263056248856) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 7896071256936496496698) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248956272664) (lf 1130525562327777302) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3440925) (lf 1071965575314260038) (lf 3440925) (lf 3440925))) (node (node (lf 123158188531864) (lf 7527082324569524437036) (lf 123158188531864) (lf 123158188531864)) (node (lf 5570617411) (lf 9150503900445091135552) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 1130511270421233712) (lf 1859683) (lf 1859683)) (lf 3244369)) (node (node (lf 101166211170440) (lf 1116987273641803820) (lf 101166211170440) (lf 101166211170440)) (node (lf 7047028805) (lf 8486466156383682871372) (lf 7047028805) (lf 7047028805)) (node (lf 13503516619794991923246) (lf 828753600028393480) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1035911484024225803))))))
set_option maxRecDepth 524288 in
private def p37453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc6b88f7f1add42763e68716a13708bc1128d3ca1331f34368508580e2421284bc67708ea11e484acd5d1efe356a849c053012640dc0705091815e4212847c093211b1b7c35bc6b70e4a09ba845c29b1f5a0c0a844c7e50e85421e2d585b11b6d42160ad8d08a10719dc7bf843d198611546d950818146027c649507f8cf219d417882e306a541f67e98668a0f713146165079844632d27b4c03f1ed13f567ea8668a0ef028c82450759aba16c46d846db8fbe1b6a839c6771a12345c2d88f7f1a2941c66ad85a91ac541be05181571a4541b636f80928d971b2c3f186908e2b01cc02a818720ae084438a87df0e3d41ae01e841100d941a602a90568db31b7c3ee86d8a0cf00f4040506588ea11e46d846c58eea024c36286e8a0c71b8c04946bd81261b7c37186b70d7a1b343b79035a06a017a830c09307961b8c82fc7cd0edd4176361826aa0b7015402b8d5aa0b3060410f5057830e074a82ac6772009414e33f867b0cf219d4317862305a20dd41a9505186fa13341e8504f8b620f2a826c67708ea11e46c18f7f1b01412e2f0837d0a1610d2824c0930dbe1adc392826a8e3b01cc11280990e39411e7bf8db4a08b1bbc06c5043815e056c68550419a2a3dfc68b503f80b6001406c503d8bc2364281dd037012540e63e686eea06f1bbc3e686e28d871b0c396503580120f2a38ec2530cee099c7fc87250016014c02b86b719de33e438e8f7f0422178467d503380e201cc68550319a82088c6b4502f8fba1baa669c13f01020114669502d80a600bc04e8101204f016c7fbc0931fee1b32804c67b0c1935166a28c9507d6351a7fac67920513fa633f86791fea3fa480490272057090c814c191043d409e80490211b31409620683c280770614039845908aa36bc6e0803b06f60062811c5a707a1408633c867506c20b161628352a01335948118d8b204a3fd481082391af2095403980550cf219d40b18dcb1fe2024c37186bd0e2e3fec1599008a04b408c6c581551a7219e433a809d195a057c8129009a0120d4a812c62f0c4607dc16850239fd2353c6b281831fea08840ad8d1f00e2409481180a302aa34e2812cff102c6372a811c24f00aa19e433a80931ff21b8c1aa86bd06a61c5c15981d09fd340847fa82210cf219d411d823f1af2362c039824d02c6057c0aa8dcb1a0634e47f880530146024c37186bd0e2e3fa46b28ff91ff60d5415983529fd340847fa823b1af201cc11f8d8b049a058c6e58ff102be340c02981551a72028c04986df0d6e1c9411082670cf219d41aa8fe906a53ff67fc8ff11ff9408666681551a72056c0a08d1ea03f19fc33c901d848e406e12590198316087a80bc7dd0ed5405635b86cd00b5404e0238080a0230744807c6f10f821c62806c0d900b61bac3ee86cca01709e41ba500986c23662803c6790435401622a843c9feb056c0aa8ff4a0073dfc27250018e363ffe04986c30dcd3ff60ab8dca9ff7061c0e84ff984ce024c3928ff78fba1b7a7facd1f1a72339609f814119ca33347f9c04501013fc633b847708e63fbe6dc8f7f1b813fae33e862d1fd53fb646184ed117d3fae1da84b09e6b18ec79a4fe9858a36627f3c6750c053f96301860c9fc71a8c300869a9fc30ebc3a0c52d09611b2636487409f5b3eb43a141938326065431b4fdf84f23ee635886128f1f3ee436587430f1e3f76181861f0a1d3f6e07682d09fb304cc0a44fd78c761a427eac29d1fa71f447e8c7e10e613f3e35b877b09053f3614282aa9f971aa47e4c6550cd519b6354866c9f8f19847e2c6a90cd53f0e7b080268eaf1b2c3ab4fc18eba0d727dfc6470d213ef60b9835c9f771b2c7dcc75706b93ede1ae82c11f6b1d5c39cc7e50e713ece17b866e9f6305c41ae4733892a143a363c73306ba1b1c3ad4faf8fc63eb63f2872e9f5709f414e4fa980d610727d3c0d505813e963298fa38d5a0bcc33747c98f9218827d0c78f0fca1bea7cfc7e50f1d3e76363873d05813e6e7ca86369f331bfc7cbc7d50e653e5601080230b213e4e3128f918d5619aa7c7c647065e0afa7c6cf711f17062c10c4f8986860c4a7c3c15506d93e161508f83816e03427c0c38d08713dfe1c684409efb0ba418f82a89ef7043c7bcc0b301a13dde35586729c4f389c71583f31c493dd60038001049e074c7b9c26b0e261f7439243158cf20c7418a4f718cf20c523a7c25104da0cec39287dd0e9d3dbe33a86a71edb0c843434e27880a0fb47134f6b87ba19741ed4f69823201b27b3c7711ecb1f043784f6386360a1c1544f61831a063c31b44dd8cba0f7426e4f5f8c9e194c2ac4f5d8cd6194432983e29eb714ac2314f598c4a18c426f4f578d5a19ca338c6510ce13d5623484849ea714cc2b24f5182ae3d2a7a7c52b08cd3d36327866e9e8f19d433c8b5c8ae3188c26f8f4689c7138c31384dc8adf15c42b786869e9732942858ca89e9306fc2d24f478cf22cda7a2c4df09ba19747a14f3b870e3cea7a1c40d1e830e141ee4f3f88220f7279ec41300d93cee2298438839310441ed41b5839206d401347ab8fc21eaa79cc62d1e6f14ac3434f358cd21a3c3e78f338fca1f8a798c6271e5f1aac796c2e70cdd3cae24f84a1004d3ca6140832906013c9e0c881e29e4b14c424a850c9e473c8c27484ed16cd3c8e5b184f317093c8627484ed1565) (ReplayFast.packedGroup 6 0x98e33c82751349081e7be815b1efa098c1038d0f02aa341433c907f03ee057c85e890e9efb098c1038f470c5e18ac33c90bf1a22343c0f88d070b422d440d18a1d1efa0b6458490c7865e2a5285fcf470c5e188c33c8159217e0b3c54a8279219a2c2285fc1591e8e18bc311867903d60b5454a90bf04f22c2285fc221200e0cbc6b58d5704aa431a131c2071e8e18bc31586230cf242fc864815921be098c6be90e316120cbc54a82d505b2079c50e8d3f0b42068c5a850e38cfe19ec86942638cf219fc33d826321a62c2286ccfd30535098e86f81591e8e18bc31186750cf619e4131832f152a0b540ef8fe484c709941318221200e056433c884f109a33d46b590d90446355c6a1818703ea431410a8c9f19b61c8486180fd0f9a1b4402d50df82b23d1c33f862f0c4619ec33c836d059e2c2454a90cd865e3632864cd0f1a1a081c85f8d1104a219e4103884f109a3d1c110821b1a16088c8668d071922079c04f8d09030e0854390871f0f9a1f7c38b87271ff60cbc13750bf844219e4803815b1a16343c83f815502be43344878d05217b339c0808c90840f42f40ad82071a1d0a0e32285350d21081e85e8221200e432414187430fca1cbc33b867520fe05540af815b02c634146738d0b2066346c10390cd192204044bc88fd12ba0b6429d88e5205a436a85ed0c9217a34440ac8cf50442401c6b58207218a336c05590bea1b709fc14d50c9a17a0884864815b200e35ac10390c6a1b3079c0f58d43044635f2863c15b0442401c6b5807302b233d46c690c7044608a46be81f7193e05740a88da31a5640b4239847708da420c6cf50d79b3e11d46d350c79b1a088433c8d4303e235f48638cbf044a35ac867c18b0439432614082b3217a0a0c3a187e50e5e088433a86791a22401c1a98d0b02be05546738d051a1e41fc1748361219a3434648822302020a6c47250bd844219d433c90cf217a0ccc1948bb121c219d419382210c5e19e486d8f7d1502086c315867521be34f285ed0cf05061d0c3f2872f044219e486c90c9065a42f410d8d68a193433c19390c902b2438a85ec62b217a0b7c16c8a2f053606742d090e6a17b18ac55490bd0536067486b50d9a19e0c9c317862321b10a0e317862305060c9c86783070502436613f90e302b2432419690e921b2079c85e82d5155143a6317862321d242f47be82cf141943a633f862f145e2aa416c82a8a1c7088433c90e18436342a867c207219e438c870832d21d2343c86681e703e232446848d0d00a2027c7fd86b78d6e1c4a874cd071a1e18ac2d090e715522bac0d190bca1cf0b7c16c8a2f03462e9a870c3270c5619d457b90c921ce341c87482d921c143a633f862f0c5619d415490e0a1cf343c33a81f105be34345d8835721cb054c68250e3a19e0c9c33f86750cf60ccc1948bb121c6343c0f381f11a120dc415c815319cd438e317862b0cea341c7be90e19502437e0d185a118fd433e193867f0cea19ec867833306522ec40a890dd84f20dc286dc67f0cf6434433f867b03e2434a867c159064e19fc31786230cf6432419690cf21b2079c0f882d521a62aa286cc1590cfe18bc311867b21b1433e0ac867f0c5e188c33d90cf21b30b3c55490d184f20db2867c62f219e0b647be8aa8a19f056431590cf141a2aa417982f115ea23f486890d7834643562d08aeaa1a705441b850d18cfa188c3168ceb09e22b4408284f909c2325455b840f0961433e31582df0b4217b45d350c98c5e18ac311867515ee0b3c16a81e70b4217b463f428386060c141418281040e42fe85f90c902b6324468790cd83ee07d468682231a0d432e0528092a193088464f90c920ce32fa864c229044a350c0f98d7ca17f42fc68890c902a234aa864c15919ea027408090c300a2088402d86cd0fba1c4c7fd8d57218e32fc11482251a8607946be50c78cee19e409e801b0101431633b86792181430e33b8679005a336c860c0b5027942fe028807302b6057c0b1815519ce346c682809d0202036437586f10fba1f0436686e5012611dc239846d2146345a85ec2df05d2283285dc28106660c0a85cc45901091f8e3f287e31fad42de68585e11a2d3d2e7a58c9084e309c4130867f0cea19ec33c90b7214a0d4a85bc271214e18bc31190b582be0b42859c62b0c4619d4858c5cb0c0542be126824f1aa142b682d8d511ade075c2d68d76a14f0984804867f0cf641ac852c15506e941ae33a867906a6077c7f34271a00e098433a867b0cf241ac804815502be056c0b186032066184c23e90a503de077c2e0908106a60d5413887290f9a1b448568cef191e33a467f824d00a2429c82450ada102014c8548d251a6a34bc1268477209142a602990ab049a41248538db5195242a46e450ab80a632646bb8d6f215304041fb8062a14f11dc2398ca3214636c2852c6770c56188c6768d511a4635842e58053049a028c7bf904908e6357284ac47708e64252835d07f20d5426e0518cb2a0d7429c84d8155039a401c31586230cea429404c80a70146180c6598d3320d6172a853d09b02aa401c84090a5849e073402a862b0c4619d40b1860302b6172c81983c5214a412484f84731ae9429612780550cea180c2d38f7320ad426e1309008a11709fc8455079a13641e465c50a38cee3dfc8418cf900564286080805aa13f)) (q (ReplayFast.packedGroup 6 0x178481a8d02a25f014433b8f7f088233e40128377070e078c67b85a7224f0fac1e5511382b2057467f910f02b633d40078ced1fea33bc12b815119d20274028807301261b943e087530dc61f343b786df0fba1b3481a8d030d160cf41ab8cf303d633c281ac0510cea180c2e085a719f234041fb9034a21b1584243400f82a205740ad815900a244340078ce919ea33fc04e825b221e449c88980930dc61f3438b90598cf23fec0e8905919dd449e0ac815b001e33d412d815119d20274886862f0c46073416a80510cfe19ec1b88cf106ae20d488c400f82a201640079127013a42046935127a21a05440ac86770cf2449c12d900d21ca04048608cd0a25b19e47fd81d122434164692500d80a240fc3cf871b03a2004c003900c801f44340a8815d00a219e4893825b2242003c69a8101207e1e7c38d8ffb03a244ae82c8d74a07f014436a86f3207d4486893825b221a0544028809d012a32cc86290fb19a2349407e80ab1ff6403c06c400fa24e096c88680510cea44843e086e50e3207440eb800f0b4e024c301912988f63fc2890d127221a05640ad862f0c46073416a812d040e05448949121225609d433a86791532401c4cb820b1a4944ae886815902b618bc31181cd05aa05440ae867d0c5619d433d868b0a7214cc69c86030c0e34dc2e58d330af2102456683d7156544a6893910d02b2056c3178623039a0b5433b912504f22a82893d10d02b6054402886770cf2430c695809d0202445602d86cd0fba1bac88a51258cee19d433c8adf065a2a32891cd311efe34ba890c6f12235447e049833d0dca1f043a9511d9a4a0874690511b80a219dc33c8101222b0364054813ca21b44340a8815b02b2014433f86750cf619e46748cf5013a096c88a8371220e0d5c88c88410666219a88cc15902a233a40ad8cf506ae057467f910f211d445e67e86071a05405680a86dea22b05640ae8cff221e056c67a825b02a233a404e80512226024c36f87dd0d9a4314667802d020e016a889c07300de33bc888d0fb195d443e33b847308ee33ec7bf8cf8a21b05440ad80510cee19e415c90c31a560274080805b0d9a1f7436f86eb221209546b5910b843e008409e510982b605446958101013a05746d180510cee431466d80ab01b613346ce8f7f1b3e01d42398092a20f35f415c8cf08e471b9c107879f0e4544160af82cca20719e469f90191acd0b1e1639076a203440468f421d83160872880c2fd1af143fe2208d828ecf1f343b350fd8dd20f3c3bac7550ee943ee33c823904351b6636c8092a1f302740a88d22a1ef359c17e8d7c858b19d433c82c4a1eb05048718cbc843b19e411b821ca1cb03f487250f3a1321b72878c0af01b143be24a85310a1d43b62988c6ca1d70cb41ad50e988b2370a873c7e70e8b1f843a250e5820e33a2871c23f2025437e3e9875aa19b1c8c00c879f0d8143268648ce9021a323a864c1050206324a863c67f0cf6044c087836ea0ef19d433c836106a53eee31d86689ee71f9c3c8c7e10f211d0e7dd87428fa71f543e947579a22056467a453b81f60a72131c27f0539081e33b8679040e098c7b9853b02b21d5c6be8cf500a6054469580a302ba368c83b8d6b043e3fd40128d570882093c6cf807508e6412283bc0a30cea01cc12690771b4e180c2d390490e2a11dc6ab85c11b3941de23d9076a17f11046cf5077849a01cc83b50bd83ce36327bec21f1ad51d5e0ac867f0cf61d5c7be90d31fcd3df633f862f0c460b541678ff503ce0b7c1218f7c8eaf19fc317862306aa3df483582d5059e3fd43ab506b86aa19e485e90c71e8d3f9e33c906a9efb19d433c89a514020cb44da453b9ee6344413182070cfe19ec7f38d090a760db41b882df1ef93f9e688867f0cea19ec33c8ff51fce42fc4d28a01065a26d416f836ca17f19fc85f4fe79a2219fc7f390bf8486079c687506ba17a2c227f3c6750cf242fc4d24f7d8cee19d40a9815702f6339c68d82b915ee2b6c2998ae49763015433c8ffb03a24164685453b9ee62ec429d90e497633424688862f0c4619e467382d5057242f454a453b9a1201541318d0d1ee6344412882070cee18bc31186750cf20d5c0518b0910c62e545d890bd1ff20b5429d81611a353dce13182070cea19e4804815b1a1a3df46848055049e41ac1a98fe7056605542d38d0503ae028c7b9506b84c6081c0ad8d0d1efa40241aa906aa14f1c5c0e8506b9a12093c02a867702aa058c68290b31a36028c7bf8d1700ea11cc7fc4f7d84e219fc7fa90a70eaf079c1214263840e098c0ad820704c619d433c875706a60d84687475784f2081c13181551a0a18bc311815f19ce1d5c168907f03ee3244080827511991d5e0b18d1b02be339c0aa8d0503ca07b48358ff51a0e32447f48d0b206611ec12c902c84c709d43ab8d1104c619d4500832d04f226d23abc2630c5e188c33a81591efa07ac16a8757217a09cc85fca010666265285ec675217a0ca41998bb0a17b19d457b832d15511d5e3158f7d03e216840ac862f0c4607ac16a8d431b4a42f43ab859715d51d5e131826105021d5c18150bd84f209d44da475786b61d5c3a14f7d82b2098c31786230cea0b3c7be8273140242f44ca4f7d8c5e188c16782630cea3df45548bb1217b0ccc6c64f7d8c5e188c16782630cea3634196832915ed) (q (ReplayFast.packedGroup 6 0x34440388f7d013a034c02890e50d6a36848618029005600bc0188cbf1a86366c040808321c6088422b91071b3e093c2348ff883ab040404e80d3001e014433a867906aa07541598353066a0ae4688807121ca3df435a8da1218600a4015802f006232fc6a18d9b0106438c22b91071b3e093c2348ff700c5430e0078d11015e059c069816502020274028867d0cee19d433d805d0d9a1f7437580db097615f42ac46b5a1ca003c68880af00e2040404e80510cee444c02e86cd0fba1ad400c83770882430c6cf5113805200ac0188cbf215e366a861c00f1a2201c404e805100ba1b343ee86b500320dec8618d9a9efb19e40c081871ef943962038da121ca10046cd50e5801e3444861c13f0282336c65f8045215f11640415045870a0f6a81fc09d207701440314d598976156c2ac433586aa19e433a81d505660d4c6ab8329065e003c68481670cfa19d433d8679027e05040b88cd5196e2d3c02280830afa11642448d5908022c7a0eac101013a034c007805101ae342403890f10dd61bc43ee87c10d9a1b940ea8093066a34ec1e6c02f00b50cd604e805100b600a40158cb721c602046a9823b215d075633b862f0c56188c33a9097212a35946b0860302c60b546ab912520d610ac6ae8f7f0b95035e080809d001e405406b8d0d03aa341c10e83351a150756080809d001e014433a8183201a40fc12e879f1a3e1c6c0ea40d7a02a035c080809d00a243c437587dd0d9a0f3465d802b00b54056080809d049e40321e6c051020243c437887c10e321bac3ee86cd013a19d41e6900d00b60974003802f202a07560ea90278b4e180a80acd79043a353a1e6c101013a0cd612a900c8413180c6c540d780a2040406b90f10dd61f7436686f10f821c64080809d00a219d4806805b049e095412e8007005e440c0ea90fb0b4e180c6bc40d782020274007900d049e095468690fb1a15003e33b867902ba003c06b90271ac1035e889815102ba056c0ac867f0cee19d433d8ff504120cd406b847308f611b423b8ff1213e180c2e08db71a5e36746d98db10c0e10f4841905508a60dc41238d81091636a41ab8225080626a219ac67d0cee188c33d862d00e601bc03a8d25197235c484f8f7f20aa133427285791ae6158443e40d784123fd406b911302a205740ad815900a20f346b58d25013a040419a80930dc640543e6800520890cd67fa8d250cfa188c33a867b0cf218b412f82511af2359c30186070b8215e46b984e51ade15842668c3b066a2cc280ad11302a23fd46928101013a40521e6d11302a205641e690e5020242a21e6c3cd01ae444c0ad8051222a001486180d904ae40ea88ac3cd01ae444c02886770cf244521e6c15100b202748408095079a349a88dc257049a35f280ac051202942a68628cd0879b04b41038151013a02846998cb320aa42a469842099fea035c889815102ba056c0288da31a6a35d404e807304ae082404986e30f9a1bbc88d420982ba19dc33c913b226e36f206bd113001e05440ae815b00a219dc15982091ac2368c69a8ff5013a04046ba8d9500e6095c0f38d4d005e0614816805b0d9a1f743b586b5227636f47bf84411b6a00941bb838703c600646d685a701ae0fac1e6513b8cea11c423a8db51b9644be2e08602a217372c884c5e11b79082600786770cf20824813d0272216354287cc2511ff1409e0079109212a444c0a88d230202056c6ab90f900a201cc12b9026a21300b48628cd4a1430144018840300b9425633b9094841319dc33a8679041211cc23d84771fe2180c2e091371b610826889815102b60144897876b0fba1b34104802f221242846955109841200bc897876b0fba1b347fa911302a201448848d2521430274850513984be35e2884d12f0ede1f34371815100a2016403982572286024c04e908103d6349a854c5e10c0e34e2104d12f0ede1f34371815102b6014410481e72272350c690807304ae4502104d12f0ede1f343718ff502a2056c6b4820900e6450c6a1420982b6444c7fa8d69225e1dc43e086f10ede1f34371876b0fba1b34159812d040e05440ae815900b219ec0c481e303ca44ec6c880750bc244cc2e0861308fa450c69591091afa027410490a8a287014412b8d2922830274049513f9fea19ec30685c11ade36046978d9d04ae027c89ec35704dd44ee33b8679226f1104011813ca25f0acc88980510cee44bc89b8d450312079c0f18d910b4e3dfc2208d971b1e0ddc1fb83ca9a8b014402c86771a923dfc2208d4706ee0e1c2668d45079144e67fa8d6903ce34f289bd11300a2056c159912f20463fd433b91391ae2427c22084cd1aee0ddc89b50238cee367c7bf84411b3a00941bb84cd2046078a89cc073225e444c0a880510cee095c8168d311efe110469b8d2f06ee133489bc3f7079144d62668b38a25f3fd4889812d040e05440ad8075225e17846b58d2504be35a40f39131a05a34f2897c2b32226014489791310b4e414489985c11a8e079c6c751339a9e079c6cc51318cea078c30181891a9d44be03a8ff5222605440ad86752262180c03a8ff500a2169c82885c11b3a34bc8978d6ea263369c69c8d79225f095c8165113801e04b4103815102ba056c0ac805119da33a467a8cff1fea02748878cef00e6095c04986df0dc61f743e686cd0ede444c159912f19f6) (ReplayFast.packedGroup 6 0xd9c099847e8e1335a410e8d40870719dc33c870915190e0600783831a22035c69581d51efa034c15e8aa1056e01445098d8d0e3a0e046d38773220e027c6c247738cea180c33b862b0c4619e42e58f7f1b3e142c5808b9504ea086c4d7820b1ad50e060078d1100e23df406980510cee097423d9013220e0e040e9871b0f3e1b9c3b9809320ee02546cf8cbf0a1643ec5ca85e11ad5404e12e8051013e423a38ec00f1a2201c47be80510cf20d9c883809f049e36146d3847b1ff2088410d8d6b0e3a088c65f90131a85361612786750c06169c35b81d28707035c15b81d5001e05546828d850706093c12a8d271a4a09dc803438380a219d433c8d2906c2349c04f83831a72180c2d3826f0e521f3438b81d320ae448229bc21f1a490e0e2f89008856f035c0078537057a0adc68881551a090af60ab81631a550ade06980d70a6e2a841aa81d50cf2361450982b7049e095480a9106856f3df4057807100a219dc33a82b71b42028423680930dbe1b8437187dd0fbe1f3436686b90ef21c5c0e985a70c06369c2d88d9d1efe367c28582bd06ee00241acc3dd07ca017a15ec051003210bc014802b0886020c65f42b794260af415b8f7d015e01441c181d30e361e7c3b990771b3e11cc1ac50778cee3dfc2208d9d06ee133423b83d0870719d42d386031b4e0e062d58da486b301c402886e70d82024c04f911306b200643ac838107061f1e3f087c70c41284e7be805120ee074438d879f142541de33c9053849e09546be90159ad6400e13a821a9b0b075406b86750cf205541a982b30e16093c12a8d271a4a34ee13a90068e17014406980590e152a866d181551a6914de0ea80d701a6003c3178623064e0ae416a912520d614dc375872b15412c3633b8b0d03ae1c6c3cf86e7012610ac2fb8dbd1b963dfc8594b0d8cea2c32550c2b904b6014433a867902662a64550879f0e36075c586c5a70be6180c6e54aa180a2284e379810521e11cae15c825b01a6014402c81570e17432438590f08e330884107470b8de21f0438c912c8dd7346c0ab8d048a6f41ac15c912504b6034c31186790c5a14bc3858537065a1baa29bc00f00a219d441f8a13099a14dc68a872b01261b8c3e687171761284e33a883f0a5e034c00780510cee188c3168ad309ca3dfc68b84730e56024c84986e300261f34853472b8cee3dfc007809f012a02846868cb11a3243ec85b86071a3d1c2e89281330e1314bc06986230cea19e43168a990dd714e426f8a8a83ab035c069800f0cee18bc31186750cf218b46848d2302aa055c16a8d571ac2075435a850b1aba3dfc2208d5b09ca0094266821f1aa20bf4545832f16711ad633b86750cf24494194832f1689075606b8d2302ae358484a80d302aa355c317862305aa003c684807100a219dc33c81d51aa2087c10d8025044211046ae850b08fe09dc6a9809f21f111fe33b86750cf22a845cc83331601075606b8d2302ae358406981551aae003c68486770c4619d433c862d05fa07545868b010a1614e46ae900315fd075606b8d2302aa355c12b81571ac242540ea8d53056b0d9c6aa41d5801e34240388051013e3fe41108225044632dc8098d3a81af075415a80d708fe1ad415990771aa91ad623f81d5056a035c0b18d61212a42140078d090202027402890f10dd61bc40a087dd0f8232dc38386e521f605d40498d510ac209646af86071ac911fe15a816303aa035c6b09091020202740b380d300a2414c6b183cd0816018a1e6c6cd0da21f743e686eb0e16036c35a817481af058c080809d00a20f3450980d70e161c343e687c10da21bbc38b872b00b60404028800501b612ec080809d00a2018c1f2847f2206361c12a9057099a169c1f08d8088ff027438440d7879a058c080809d00a205d406b86eb0fba1b34392805b005200ac01887091b0e158423f4709849e09ba23fccbb1afe42bc6c240d7813a04040ba8a130cf619e433a80d705660d4c33f8167079a0dd40b1800f00a2405403880af02821c2406d87290e5a1ad43e6879f1b0e33246a686d10dce093c023808300b6018c049803108fe43a46d650158abe346a509c67b0cf219d406b82b306a619fc0b383cd06ea040404e800f00a20cd436686d10fba1f34375870b0e5205d43848d0d049e099c110822321c11c260b180af027e050406d86b51b0e3324671824f04ce08847f946b58cee19d4298853520fe25821e6c0d70566058c080809d001e014483b8d0f1b2a02bc1e68d41066a1b343ee86eb098a036a1e6c00f21ea343a19ac05107990ad6080809d001e014415a8335202a1ad46888d7d21e21bac0a087dd21ca32fc366805d21c600bc6a146b5856a0cd4080809d04b6403219ac2b5001e0754080809d00a234246ab90f10d6a1bbc65b813f0f9a33543a88ff3226e354412b82bb85fa0ce215ac16701a6003c0b2852f03aa040404e8051066a34246ab8071015e0aec15a86b5196e04fc66a8ff3044244dc6a8825705fa284c8718d3b005e061410787210e3e1f343ef86d10dde1c2402e80db09ce05d2509c00f1a12355c6a882fd04ae088466a8d5500e2014433f867b0cf2354c1b88243054a284c14e87370ec21fb433c8675161a3fe484b868ca26f088402890fb0476354c69d8251005e099c02d9115a1321ca235ac00f0282342219ac00f0572)))) (q (q (ReplayFast.packedGroup 6 0x14f404985a70b621b7c6da87dd06b10cd62fa82b702a6057c028867f0cee19d433d847b066a0dc41c0872b00e2024c37187cd0ede1c2c5d88d231aae35746a9868b1fcd2ec65d8867b0cfe057c0a983710cee19d433c818103063df410f91030d1634946b88fe786ae142c5cc4bb188f6014403880930dc61f3438b86df0fba1c9433d867f02be054c1b881d105663ff43458fe7176234c428586b49ffb19e46b58d7d043608841354fe78d162ec41ab8a130d692ec6038847b0cee19d45cc90131427142c6c1472b8cf619fc15b815f02a60dc423d800f0cea34246888d051a1a1a2c1ab886720250e0615b815f02a60cd423d800f00e60e046848d111a0a34341ab9012866b11ec2fa800f00a219dc19a82071a121cac8198d0b216e024c2f08f7f08821b8c8398d1506ee0e1c3e68d130ede449a395c00f00a219e410f90fb004a0604658806f0056024c29e86df0b4e16c43ee8d1506b31b341ac433588f617d415b815302be014433c807101261b7c37186e50fba1f343e086cd0ede1c5c3ce83810e161cac6918d2b1a62349488e868b0a16087c19a8543004244b407c84bb056603da395c47b0bea014403880930dc61f343b783810e161b943e0879d056e057c509868b0e56142c6b890fb02823312509cd6b21f6050465f472b8abe150238ec6770cea35ac6b8868b0a16317a385c0510cee19e42108441004a0ddc1c3821f1ada354438e909e870311ec2fa805100e2024c37187cd0e2e1dbc37087df0ef21c7c15b815302be19dc1c08f7f08820ddc385838720aa1cac5868a130282330a586c141196d284e02885b120ad1cae0288d231a5e34b438ec5b1224d1c2e33b82b702be054c23d805100e2024c37087df0e3e1de41c0844106ee3dfc37187cd0ede1c2c6918d331a5e0fc4827470b81ae0adc0a9867b0cfa15e433b815f08f6014403880930dc21f7c38f87790dca1f043a98381087a110c7bf86df0fba1dec33a86790e161a2c17e833b02e22d3a385cda11b3a15841f88480870301c423d870b1aae3df46cf850b0bc20e02385c6750cf21a2c17e85dd16b90ce633b8679067234aa384c5e1168117d615b815302be035c00786770cf2027404f8095014234146958d351a72349c6598d3321f6415469283399a620bf42f0850b16810ade06b8003001e014433c8ce719da33fc0388339221e0adc677821f004a17d4681825d0e1214f404f8095222233c2384c6230c5a169c2d88cf909be0f8a2fac003001e339c06b8cff0cf20adc6778ced0436443c19c807100a219d430185a7070614f4127827519e114f680081d2856f000c06b8cff221e33b419c800f19ce01c4028867504aa0adc68186030b4e074c38d879f0dce024c1c1c09f014233c43038cfc856f000c676825501ae33fc8878339001e339c03880510cee19d415b8cfb0a161784631868b19ea0554674809d01261b843ef871f0ef20e0610885ef08650ade02886771efe10f42208cf908860ddc1c385b119ee00c41f583cb0ed61f743b1839c81af000c0b08ced0672003c673807102c633d412d815719d20274317862305aa014433b862b0cea035c1ab906b0d6a33c415b8d030c06169c30381d30b9633f438d8f7f0f3e33ec373846901250ade19c800f19ce01c412d809d00a20adc38d879f0dce1b54049842b08de11e48518cfa856f096c0e985ab1a01035e001816119da0ce40078ce700e2058c67a825b02ae33a404e862f0c460b5402886770cea035c0e985a70702180c6788d030b6233e47bf8cfb08ea024c37087df0e3e0adc67782fd0bc208521c0c339001e339c0388ce9013a33d4028867f0cf609841b88fe71b0a340c2fa9012867319e40c08187043e33ba06bc051000605840b18cf5001e339c676815719d2027406b825b0e261f74392833904de441a19cc1610006055c674809d001e339c0388ced02c633d412d80510e361e7c37380930e2e1f343a887210cee18ac3118675056e33bc0c382fd067608542fb8d030c06181c2e58cfd1efe11a467d42b7801e0584673815719d243ec0eac141195d035e038825b0cee19e482c871b0e261c5c3cf87dd0f9a1b9c392875101260ce417e8cef043e086c01282210882099c67d8cf108ea11a488b40038c5e188c06980d703aa0adc1c0832705720b54001870b0a7a025439582b9064e034c00781650e3a02bc15c825b00a219e41c182fd067a07440c08183043e440c69e90e319710cf633b871b0e2e1e7c3e686f30ea2038419e85350a7211fc0bd8ad48a7b0ae400180af00e2096c19380d3001e014439581650e3a1c240c181d10e361c5c3cf87cd0dce1bcc3a8809301c214f419e47738cee11d423c91228e3b0c9c007867902ca36546c3836708fe04cc542470b81ae075415b83810572034c3178623064e0b54001825b00a2027c35b870b0e561c746e5472b85721cac001471d80e2096c33b86750cf21c746ba82fd151a2a645868a948e3b19dc33c821f0436009411084411ff211d46de470b80a2096c15c809f0d6e000c038800f0e160e0c38e868b08f6447a38ec6791ffa4404110821a8d6f19d430185a70d6e075a001c25b001e1bac5d8871b0e261c5c3cf87dd0f9a1b9c36a87250ea20cf43458d1f0006343404f826e8007003c02886071a323474050846d0812024c001805e8e130e0c17e91030e12) (ReplayFast.packedGroup 6 0x340482884cd1b7e0f441bb84409b530fdc35e4d5f801e000c7fa903304a2014404986e10fbe1bdc68a8db51ade33e417e80af026a41242858225210636c2375c67b0c2611f40018ff5001e19fc33b86790dd634546da8d6f1b6e11cc17e8db1087a420c82a8f3b091608941238da90806266a375c67b0c26000c7fa800f0cfe19dc33c847708e21bac6ba8dc91b7a0bf41fb843d20aa122c66482471abd3ff636282510cf619d480480030c26180c2e085a701ae003c7fa90330cfe19dc33c8d051a4a34dc69782fd07ee1af42388d31087a415424582471966357e112899a8d7b014435e46c5a012000c33a86030b82169c06b800f1fea40cc02882bd0d8a34946958d371a5e34d4126815f07ee11dc6748093099a43f2362c0d7057a402400186750c0617042d3800f1fea40cc028815302aa33d41628da51b3a368c1fb84cd08ee1b141e7477388ea1dca1c0c0510cee36f47bf84411b6a0ddc1c383808ee719dc3b9847b08f2055c3954ccb9efe36f21e6c5f501261b8c3e6876f0cee367c8118f7f05663674266909286b3000c7fa8d6b001e40cc0288677005e061400c821106ee178485f40d78cf6035c306426fa0ca36e42388dc084db368c0b08cf481af09bc00780031fea40cc02886750cf6180c2e0861304da08841ac824d0446089466580d702c6372466483cd20aa1b346de87dd227641b2665c0031abe05846a681e71b29035e1368359044a088433d80030c2619d430185c1001e3fd481980511ffa0f346db80d7199611c482a8dbe9ffb09b41ac8225049a19ec00186130cea180c0b3800f1fea40cc02886cd0da21f743e686df0e52024c89f913d08e232fc7f8d0551b3d357e0808ceb03ce33ca1e6c05100c6428402d83f71b5200a485c8cc286b3000c33a86030b8209bc7fa80591aea058c0b082c51ad633bc89e9115215509b633d80030c2619d430185c104de003c7fa903300a219fc1e6824720aa09b46ba8d6f1ae2058c23882c5209109b633d80030c2619fc7fa83cd048e415433a86030b8209bc007903300a209346af816306b209b41ab8d151a2e11c47fc4d5f800619d430185c1001e3fd481980511b6a36f4238904884db093433d80030c2619fc7fa83cd048e415433a86030b8209bc0b3800f2066014433b867906e20d641ab82fd1ff209b45808b090e521c9c21587cd0fbe36fc6d886d10e3e0fdc107800700bd0f3600186750c0609bc0b38ff50cfe19ec33c827106e20b141ac8357133226dc19981df13150d6600186750c0617040288da31b4a36740b083f719ea09ac080872d00c61e7c36a433586ae0bf44cc426f8006003c33a826f08da11ec23984771efa3fc430185c11b620ade0a0908284df19ec306800f00063fd4819805104de0b1404982b70dbe1f74392913d21790b1688d82511ad50ade04990490dbe1f74392913d1ad6088c6a1426f800619d430185c1001e3fd4819805104de0b141aa82b7049a423a15bc003058a0d540af8ff500a20164677904302020f34855426f800619d40af81671fea19fc33d867906ea0d4c159826f049a35a2137c00f00063fd4819805101261b7c37187dd0f9a1b343b786ef206a04048788d0e81af3fd46bb824d01261b7c3ee8725227a09bc6d28355058a365a001c00f00a2035c15b815f02a60d640018d091a46355c6b0909500e2027404986df0fba1c9419a913d1aa50cd615b81530006348c04e800f1a1201c41ac805101ae358484a80930dbe1f743bd83350c0e358c6af87578ac21024243400386b219d419a86030b4e0adc0a980d7001e014433c80030eae346c69a8071013a40048098d8706ae36140c081871ff9404e33a86030cee18ac31186070b96370c7bf84691b79400604986e30f9a1c5c33c853d20ae44aa7fec21f1ae91d5e1ac8675066a180c2d382b702a6003c02886770cf21d5c682809d1efa3f9c10f80250302110429e80751a2d3f9e8198d0b030e14f27bec67708e611dc820475786b219d419a86030b4e0adc0a980510cee01c43ab8537176214f4239847722452ec604f80a11a4e181c69945378cf206040c385368eaf01c400183590cea0cd430185a700a219dc31586230cf202742e583c51efe1d5c0c08013000e061c10f909f08e6142c04986df0dc21b8c37287dd0fbe1f343e086cd0dee1c5c3ce805b026a075c199816b0a811d5e29e81d308da11cc3898dbb0fba181c392913d1b051c2e04983572119000e1ac8675066a180c2d382b702a6057c06b800300a21d5c6958f7d1b4601c404e853d0beb19dc23984771b3e3dfc6ce4359856e057c33c835904b6414a1acc2b702be19e46ab825704a235448018d52866b0adc0af833504bb0d6412e825f1aad0d666b2825b1b4d0cd62fa82b702a6057c06b800f00a219fc33b867b0cf20cd46b28d1f1a72369c6e58ff100e2024c37187cd0e2e0d646bc821f004a06042208dc10a16074415986b521ba11fa1acc00f1a3e01c40288ff101261b843ef871f05fa061c107822119c90cd62fa82b702be035c0078677066a35846d18d1b06b235d417e870b08ea11e4395d0471b791c2e1ac8d75030e003c68d807100a219dc04986e10dc61f7c3e6871f0ede08542f08dbd1efe11046da8377070e16c41c0d1271b590d660078d1b00e2014433b8679043e00940c0818b088235346de802f08ea)) (q (ReplayFast.packedGroup 6 0xf2c6a582fd001e000c7fa9033066201443b580930dc61f343b786e10fbe1de438f815302ae00a41c08dad1b9636f41bd85e1042610c4110844300f6021c664438180a235dc3458daf1b82340c1f5837b099a0f22014c15702a608241e58d4b05fa003c0018ff520660cc4028876b01261b843ef86b9070200a4026804f0092339c6bb868b1b82340c6a7837d015e061400c4ce799c6050c664438182ae054c10483cb1a960bf400780031fea40cc19880510ed6024c37087df0ef21c7c1c08181042a442c17e8cf71aee0df46d4438182ae054c10483cb1a960bf41c0800f00063fd4819833100a21dac04986e10fbe1bdc01380a9026a339c6bb850b1b531a2c6e04ce784120f2c6a582fd001e000c7fa9033066201443b580930dc21f7c85787790e3e36ac6de8cc906fa40021c0c2090796352c00780031fea40cc19880510ed6024c37087df0ef21c7c1e2862b0c5a007c1bb839719ce0bf467b8dab0702055c6d48dbc87030bf400780031fea40cc02880930dc21f7c3bc871f215e0e046598d3120031784109807b08610e0606b8381000536ae06b80031b96055c69c90af070133de17e83c50cee188c33c862d0a5e33dc0a984e51aee1a2c6818dc1099a142c5974d778c5a14bc31183c509ca19dc33a8679168a2ce428584cd19f5352e0018ff5001e340610390b71a3d33de19390af19ee050419c8d3899ef3314666850b086b178421a4ce78c560f141e5862d072e007c00780031fea40cc198805104121dac04986e50f821e746bc8d0b1ae2150c8578cc180063fd4692800f1a1632f60a08cb88a87054c0ab8cef1aea1334345850b0a851dae12b913887970cc4104800f00063fd481980510cee10f4220845320aa110c1e58d791ada097c35e809287970ddc1988209001e000c7fa903300a2095c04983cb0d7a36bc6898cc10d160bf43b5814102a634b23b5c52f078a188c33a86790c5a139489a8cf68d7b1b7c3ee86cd00a21af21e5c00f00063fd4819833100a2095c04986df0fba1b341e581571b5a1af6018847987d6017a1e5c00f00063fd4819833100a2095c04986df0fba1d8c1e58d2d00620fac1ce43cb801e0f2c0b08d1b028233221e5c00f079632bc0a08ce68797003c0018ff520660cc4028825701261b7c3ee86cd01ae04041c08d1300620fac02e4381828207ac65e433184120f14007847908ee11ac1378d1f1b96371c82a8157199a050469c4209878a035c0018ff5001e016433e86770c5619e4303820908ee11c42358dc31ae634646e28dbb02c60fdc21e84411b420e1c17e84190b3e36ac2338b170b32438c6a5420981ae19d430386030b4e000c0078ff52066014433b8209066235dc6e2825707e2024c3b586e309061f34221876f087a0f2c1be8dbe8663082406b86750c0e180c2d3800f00063fd481980510cee0fdc3b586bd07020cc41e783cb099a0ddc1be844119f6054c6984331a06619dc33a86790ede1dc43e687c10dc61bc404982571a4a342c6b98153090633bc22180af099a10f40708d71066e0cc42858b44870301440018ff5001e40cc33a86030b4e08241fb876b01ae181c68081571aea0e046e14d018d7a01440018ff5001e40cc33a86030b4e08241fb876b01ae181c6928d330703095c24380930ab61ba43ba83808d7b01440018ff5001e40cc33a86030b4e08241fb876b0cee340435e84870ab60e043b787710f9a1f0437186f10126095c6858d7502c2156467784bb0202372605780da8703014433b8675079e0f2c25d837d0ab20e0235ec3f70412035c33a86070c06169c00780031fea40cc35e4d0180a2000c7fa800f206619d430185a704120fdc3b580d70c0e443435ecd7304ae1af23b5c6770efe1e043e687550ede1ba41e5809306ee0df412b84411ae1082606b8003001e082468890211a1d082606b86750c0e180c2d3876b1b4a37140aa815f02c60fc469b8d01041237223b5c0d70cea181c30185a700a20fdc8008aa1202a34ac6d0815319ea02bc26683cf0ed61dc43ee87c10ef61bc424380db0ab603e46c6836702fd405606b8003204205546944aa1857a2a82800c3f701ae19d430386030b4e014433b90010a5e058c1368da1020202bc80a83cb0ed61dc43ee87c10ef61bc42438d5901b5405600490c2a003035c00190011b4640846ca500187ee035c33a86070c06169c028901502be4004104c0af0411405633b8da10ac2121c3bf87cd0ede0f2c1bb837d217d40060b380d70006003c0b2902119e5362e84c877e841301440808d8a81af000c00780510cea035c68682091afa05540af81632012349c6788d870c061bac08080af0b4e36246c083f708ee362e26680db1ece0f3a104c00301ae003c686867b041241346c586eb0c26360423b84711b0e360c0ab90551ffb349c0a08cba8413000c7fa80d71ace095c0078d0d05fa40cc028867701261b843ef86f70e3e1de41048d811efe360c36286eb1b1636a62f08d5f842617bc21846eb8cea44ba362c25705fa005400b8135085a0852104c00f00063fd481980d71ace095c02880930dc61f343b786771b120fdc10483cb06ee0df487f42098cea169c2d4820887a313343458b3881af003c0018ff52066014433b86750cf6035c80486030b4e1704309847d0d8a09447fe815302ae1bac04986e30f9a1dbc6af8da91b92) (q (ReplayFast.packedGroup 6 0x1bdc81981650cee09b419d85411b3a34ac7bf813f0282367c66d8cbf0bc2011421984430105150633b86750cf20bf41e58b4516823dfc3459108867734e46d38ce505fa088409a8013041d09b633b86751ad634942a18d751af21a2c2a0817102d62e6486389608427000c06b8029079a003c7fa903300a209b435c878102be1d5404886e90125001e01480d7001e000c7fa903300a219dc003815502ae0824048812f079a024c37087df0dee1c7c3bc821306763dfc21882fd0da236f434585dd1e8d1b4617e86bd8bc21b146af447999fe142c67d44319b96142c198433b83d6363a109c00f00063fd48198029000e0554048805101ae055c1e680930dbe1f743bd86770dd6181c6db8db51b66102428584830e3236c2098cd0308ea33ea048c09104ae09646ce86eb1b4d02467fa8d6b1ade1bac3b540078676058409980070122018c09887731a7104c60018ff500520d6404881310266035c007903300a204fc0a0821308de11d48418cfb19be33146d8810121c63fcc6a48221005e061410787210f9a1aec36886ef003201741c0837707ca108e25d83da842705040488131026619e41988ce5199a11a42158423044208fc6e38b290426353c01d87210f9a1aea1acd09f08ea35e2031c02901ae003c0018ff52066014437586071b6e34bc67c8d6f1b66102408083cb0e421f340314007867605840b180031fea0d6400382bd8ed61af2003c33b02c605841ac81330052035c00780031fea40cc028867701261b7c37086e30fba1f7c3e686cd0e0e1bdc38f87790dde1bc41e58f7f000e34e415e8d310d8a17842188213088601ec11080871965001e098813302c2058c01480d7001e000c7fa903300a219dc33a813f028211e4080838121e212ec15985590ab605d43a985dd0202003c0018ff52066014410a906b000e439402e47538566369c19885df20d511e66678caf21c611e21e5cd2f027e050466e8cc321c63fcc1e58d468de3003c0018ff52066035c6928cef1982438c89843598052035c00780031fea40cc3758d2f19f235bc6ce814104ae330c871902d1a8d0cee00780031fea40cc06b8029079a0144097833b02ca1ae47f4825901261b843ef871f0cee04cc37883591b691bc6099800f00063fd481980d700520f34028812f0676059435c8fe904b2024c37187cd0dde1dbc37087df0e3e19dc28586f11efe34c467d813f0282337c66290e31fe6088467346f18a1604c4099867d0cea19ec33c8d2f19f236c41c08141210614c429c847d0af22d3a35cc0d70006003c0b2902100521bac6c740638da2018a19dc00301ae00a419d83cd8cee0f348948db52276332a1e6c6eb0c0e36d42368db28677000c7fa8029025e057c104825705fa003c81980510cee024c36f86e10dca1f743ef87c10ef61c7c3a9826d067636d46e583599a6a3dfc09f81411b7a338c66485e11fe60884109433b8412095c17e86770a160cc4345833b06b234bc7bf833886b319f433a867b0cf205c42bb8b4e866319dc7f7426d8052035c00186eb0c0e36d46978db70eae36ca104c6771b3a368c7bf850b1b3d04be84f850b1ae900a600780031fea40cc0288209066200a468f8d0b196a09640494029805208240018ff50cee19e40978359168209b40b18d6b1b4e0f342fcc5e11b3d09b633b86f1025e19e41ac8b410cea2d141368209078a003c315862302ca3fa42f985c5167d0d66378826d06620824098835902c617e435c46f184da00a410483c500063fd433b86230c5a059c0aa8157154235ac6d383cd19ea13942668d9f0bc2142c61646bd9ad609646d345f980063fd400780510cee05947f482591a4a33bc6ba84cd0a160e046b886f108821f041bb83870ee20f241f58d6c84db00a41988209001e000c7fa903300a2034c0af826d1ad6369c12c80930dc21f7c3bc83cd2096367a1e6c00f00063fd4819833100a200a41048da71ad60964049867708821af41c38d9a825f00a410483c5001e000c7fa903300a219dc311862d026604bc2fc816702a605540ab8aa119ea13946b58da7099a096461685e1079917e61ac816304120d647f4815f078a000c7fa86770c4619d431684e50d7209646778d75099a30b42fc8c308d730d640af80d700064084198800f1fea40cc02880930dc61f343778d2919e60e042668d9486b300a4198820901ae003c0018ff5206601446b58da71a56096409f81410126336c65f86e121c63fcc3ef8d4304421ae438f835899ef19f433b8081010e007c024844108bd339e00780031fea40cc1078213030a353c6a685e11a8900a6104802919a719ec3054cb58412003c33b8d4b08821af41c38d128e33110c21e45439a4a04fc66b447999de32bc6758ff30797061438c438180a2040406d4029801e000c7fa903306620144104876b01261b943e0879d0796352c0148d791ae2150c6928cc10dbe1f7436680d700063fd4028813f21c6335c69e8045005e42bc23c8d6c805308241e58d4b001e000c7fa9033066201443b580930dc21f7c38f82fd0702083c11080288703082400780031fea40cc19880510ed6024c36f87dd0d9a035c0038cb507ee017a014c02904120f2c6a5800301ae0e041fb8cb583d6365a1c0c00f00063fd4819833100a208243b580930dbe1f7436680d703ca017c015802f1a42334c65a40298412) (ReplayFast.packedGroup 6 0x142c6ca476b841e004c0c381351aba142c6b047538ea6340a3abc48f0c250b1688d82c51acd1c66311862b078a173c6ba872b0e311d4e2f08cee8e5735e42d88d508e3319d46bc8d5119de1a2c15c8af28e1318bc31181e303d60b3a378c25b1aa11ba680b86cc8da3024c7e786de8427084c6b246c586ae2c0235ec225133d11fe35a847e8d730d5c23f45f985fa0ae454645f7843635aa2eec68b0b62317a2b8c6770cea19e417e868b1689150e33b86750cf22d1459d8535165d150613b821a886b1db43ef8778886719dc23684690e5510c66a890fb196d109e049903701b510962f08a9486b31bdc38f877906b10f4623e8612879b0ff424043cb864e19fc33d86791b02055c697837107070d5c5844377891a184a1acc2fd04ae01c435e433b8572403219cc339000e35ba19cc3c508e2001c6b8433584a2096c6a943318b522d5a164cd611b9618ac31186791b6a173c15bc5b116ad084e2d68dcc84233fa46d34209805601f2098cdc10c56188c33a86790b9e41d45ac40d78cf6184a046ccc5048e00ee112833480530b242e540178cf2087c012800f8cee1102003c62b0c4619d47fa90b08007003c003809f012a02840018d0d1962346482a86071a95000e00380a1012a027c00186770cf2005c0aa81570052420c01d808d0262035c6d18dbd1b960bf438440d7826200ec0038095014200a4841801702aa19dc33a867904122d045a280d70d1617e206bc03b0cf219dc1048003000e027c0508029011a005c0a98d0301ae131459742098262000c003809f014200a4046803b012a420c00b815702aa054c33b86230c5a0bf467a8da71b3e178426f907a8263000c003809f014200a4046803b002e055c0aa81531fea19dc33a8d6b19de35d46bc868b01ae131461840d7802e055c0a986230c5a137a046c6eb1b02181c6d9403b800e025405080292106005c0ab815502a6027c0018ff50c4619d433c862d041204bc06b82fd007610c40468dbd0d16137c2628b38811b00a400b81570006001c04f8095014200ec2188ff5025e055410482fd02a6035c31786230cf218b42f08571020a243c0bb817916122d2c83584e9059e0b9c5ad403b8dd602446d94029802e055c0aa8153000e028404a80031fea19dc31186750cf218b41e284e5007600a4098821305fa2d045978b4504da1784345808d042233fa136cdcb099a340a109c62d0c460f1427286771b4633d46d38da1197e133482a85f9185904c63168623078a139433b86751ad633bc6ba8d79099a1a2c6184029807618b400b81570c46054c1e284e502aa001c0508095013e000c7fa806301ae04c417e8211011a142c0148d86842308441098cc920aa370a109c6750cf20f42108cccd20aa371a046cdc11b7a1a2c6bb402980063fd400380950142005c0ab806302aa04c417e815301ae02bc01d808d001e40cc1be850b1b96178401481e51a9904c66d18da1197e142c7f840d788f232bc82a8cfc80c735d465c8d730a1641546b8403b8c5a005c0ab862302a60f142728155000e028404f80031fea19dc33c83830076018c098860721ee035c6c341318cee19e46d08dc305fa035e2668b2e80c7000c7fa8007013e028401d801702ae055404a80911b420bf403140918c0e32ec6c390551425018e00b8153000e0e0c31681570c460f1427280a1012a016433b86791b86331c6e2850b099a0fdc6dd8b11087a115c20c403b9ace181c6b94017800e027c04e80031a4e005c8108d28802f001c04e80951966028469990551a62000c7fa8d25002e34e42f086770cf234ac01d82fd06f62d04696842708b22ca201dc007013a025465980a11a66415469880031fea349400b8d390bc2027c693808d001e40cc695833905fa34d40b08ce9015e00a40f28d20805301440178185219a085200bc007013a2ec2003c003001e19dc01480071a2a3dfc3758d4a800f00a406b800f00063fd48198051000e00ec0a9815502ae02441e680930dc21f7c37b871f0ef204c4375867702623dfc109806306ee02bc09a82fd1b3e178421a8433002e17bc10840639a06018c6d342138cee19d46b5909f1aea35e434585db18c504c667c8d6f1b3a018e05782fd026900ee031821302c2058c0038029001e000c7fa903300a219dc33a867904da0cec15b8f7f0262435c05782fd168a2d0409a85f70df234e419887cd028211a421286bb199a371c591803b22650ade6dc8d2f04de11bc15b433b84da018c00180290426058c0488161000e035c0078ff52066014433b80930dbe1b843ee87df0d9a1bdc38f877906760d647bf8377015e04d417e8d2b1b3e43940808435001201721bbccf519f61b1421a43599b3a0bf41e5426d80c6000c014821302c602440b08ff506b21bc2031c0030052084c0b1809102c23fd43758d6f1b3a0bf4031421380063fd41368213005202447f4825901ae40846b4426d8426000c06b8029079a001c0078ff520660144049826d2042057c7f4800f00063fd4819805101261b843ef8779000e19dc2a085431efe0ddc00a80af086a33ea1bbc5430a8234a433b8f7f001e000c7fa903300a2024c37187cd0dde1b843ef87790dbe1f74366800719e60e0408084bb06ee10d46c8437780a20ddc00483db07ca01722a1c0291b1d15060018ff51ad109b637287c10f3a1b843ef87790e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc19a80710cfe18bc31586230cf619e41b8806302c20b5423f803b03aa0bf4107803d0c26172c208806d01f2085415b8d2320de33b41ab913d00a62c24396842b1ffd0ade17e807100aa061c82b87170f9a1c8415b4215866a354c678910700aa415c80790f0841f000c33c8c971936324c647835705722a120eac16103a900ee33d867f025e0dc431786230cea180c031816105aa11fc2d3833500e219e412381d505fa3ff41078d23007632da107c05520ae061c02a871b0e2e1e7c3e686e70e420854107842b044a426c04941d5866a359c6a88d2519de01541ab80a305721ada08bc67f048e000c64c84791935018e33d867f025e0dc421282b503aa0bf4309806308663584285811683ab19ec33f812f06e2354403181d4811b35c46c1867f0cf20232198c2fd025e0cd4038867f0cee19e412385430662089404c899f10162694285842b1ac2024c0c387228a87000c33b86791e961af4645454185fa19dc0ab80030cfe19e43168c9b1b0e142c15d811f03ea090c69f899f045232ec01e80851fc201b223cc0030cf2324c01d8c8a88631b94049406380aa19ec33f812f06e20cd40388679084a0ad403182fd0866045c2858d3506ae028c584842b01261b843ef86f70e3e1dac1118d4d03ea365208bc03d0cf619fc1b886770c5e18ac3118679057611fc58082d506ae045c79e81f50b4634b469084311a6d10ce01e86770c5e18ac31186791b0e142c15d847f05aa045c79e81f51afe168c69f8d890863166459e4063807a01dc33d867f06e211f419a80710c5e188c6b38d251aea018c05186b908e60aec04982b305aa1b8c08b87cd00da1c5c20890ac856b19fc33c8247056a0bf47fe84310a1634d401d8cc8886319dc33c8b01133e0d5c1128cb2884b000c33b86791932326c6498f4b05fa1b12198c67f048e19dc33c8cbb1992142c4cf907903ea0aee33f862f0c4619ec166836d08fd0ade10782138442419a0eac67b0cfa15e433b8d671a4a35d46b983570a1615845c8412f8cf204bc68881d5200634020eacd0904b6015468b80750cea19e430386031a32169c234821321f6087c658818103a9084e68b86071a3211a433a86030b4e3424109809b056e32c2109c25b00aa3f9a097c12f04250ade30382b683ab026c29e413183aa324a097c623025e04c433e862b0c5a334c2e38f43096109760018cad1e9632a46498571193243ec0eac141191504be09880710c5e188c33a86070c06169c0978d5d1b7e015412d81d505aa33ec05782b904ba061c07081d91b7a1c6c38b81570f3e1f3469886f30ea203640b482ba84bb19e48018d7081c30ae4057825b00aa19dc33a867905fa061c5468a9903b214e4070871a83ab36ec1e2815302c234c43bc8dbd0866024c36f87dd0ef61014886412f8cf2400c317862304ba0b54303812f02ae075415bc27519ed075633e8463056a0bf413681d505722c3469141d583aa33a215accbd1a4904be317862304ba0b543038131078a000c33e862d02ca0ad415b847f1e9604bc59782fd04da117c207838509be0f6a15bc60704ee33da15ac67d08f2118c15b82fd04da2cbc15c82b4856f19dc6b98d51197204bc22482b9157d097633c900302c2181c0a98131078a01c4378825d056e0bf413784251ac2061c198442582a619fc33d850b08fe07dc1b7433180aa05840a986750c06169c30390131a6a284c6e142b78cf619f42bc86770cea19e46b98d25025e35d42b08ad518ae0ccc59d426f8cf619f42bc80030cee19e47a58ca9194e324c2b08b3a84db19dc33c8a95151a10a4544425d82c2181c33d867d02a615e4317862301ea0b340fb80031e9632a464c82fd0a8504c60988213800617e2098c623216618ac2e7862f0cea19e41098d5d1b8241d42a090b31b8241d4311862b0b9e19dc33a81611b7a1a2c098813318bd084e859825d0c4618ac2e7826f20b601c431786790bba0b5410981570e3a0adc10290fb043e060413683311a4605042184331857233e46748caf0b62025c29e426d84da41c4843826d8cee19e413642b78c4618ac2e78679084a0adc6ad8d511ac60bf42f083308e3b188c31585cf0cee19e46b28d031b720ae46e685ad04db2a4c0998ad8842718bc31185dd05aa42cc33c82130e3a09b410d45dd8c4642cc33f862f0cf6054c0b085dd03ee0b341b7876d08fd150616a8cfb05722a4c57982fd065a35c42a08aa6856f0ae415b82fd19dd109633c872b05fa109215ac2b508fd1c7638e8d7484db09b45978b3e84db188c31585cf0cee09b46b28d5b1ac2358c28585a915b109b6316862309ca19dc5508ad91596421c1368db89543142c6e5908715411776311862b0b9e000c33b8675192e32b46518f4b0bba32a259fc27308fd11e633e84630cee19d433c847919fa32bc2248b23181e0ccc55f46d98db201f2070c79f0de60382597c50b08f20ae46b045f98bf2327a15bc679057233e46818753056d1cae6bc862b0c4635bc2e7872b1543176c57845f983ee3632164c62f0c460b5400186770cf2325c6478c9f1e9617e2109c2fd0cea19e410985e116ba1a2c16442138c4618ac2e78db91b96142c33b867905fa15c41098b3e9427029429e47799b76029469847738006324c0528ca68e3b35e431586231ade173c395871c8de31bc412b82551aad1bc63788d6a8edb) (ReplayFast.packedGroup 6 0xc64d9081191e324c0298357218a323405580fb02ba32a423980930dbe1b8c3ee87cd0e0e1bbc0ba80d901b60acc298847e83ab02ac07d80d8811b000c04681eb03da327201bc0370031023601d81510119074e0e98cf2825f000c64e408d800617e469d803b02b218bc31182d5011a07dc0ea81f3025e188c31585c7025a081c0ac862d02ba076403584df07c2075c81e8d9883b319f431682150961075e38c8d6e83ab00ec0ac862f0c460b54046860703ee07cc13a9007025f19fc33d836f00760564317862305aa1bc46c8862b0c5e066c23f815901ae04b4103867d00ea10ac21684291ad233cc0e9812f08c6117c862803d1aaa061c7fd871b0f3e1b9c36081d501f201b41d18027015200640eb8cd1006e34820ebd0cb1b25075637386f3012603640558cd1014a33820e9c2b91aa904be0eb8a9c81af014c02a8cec811b04b41038159000619dc33a8c97194a324c647805504b601d415c8063195a11d42f08c99200e087487d8221192a322c04b80330db210a40ae8adf0d1632a2031c07500aa000c33c8607194e1dcc23480930dc61f3438b806303b206040c3821f1931018e33a90268077000c01d8063192207bc68740638076000c046806300763fd433f80d7025e074c0f781e9048636440ab82fd0cee19e46bd8d950a16267c1118d4083a704bc17e80d700c600ec7fa800303a607540f38c9c83ab000c64d867f0cee19e464a824303a9074e0018f50825f00ec7fa8003193207bc6b440d7807607b400181eb1939018e031803b0006023664f81ef1b19018e33d867f025e0dc401d8ff50006018c6528d31011a3fd433f906703d2090a031c12f00c64022048c0e50179018e01d812f0cf619fc1b880631fea0b1481986750dd6035c301809103a60bf40ef81ef03d211fc121821304ae419c107825d1a4e0264659425d8146025c65d425788e210ac1e5421380ae363a107cffd20f241220e9cd671a4a0ce46b780a300ae1c2a048c6750c061bac33d867f06e23fd41629033056a01dc0ef847f0a16024469a8db522760d5c0518057022f084c7fc40d7825e035a031cff5000619dc33c8c991936324c08b82fd00c60d5c3758b091602035c651842915fa32ac245845915f60fa4650412f8076000c107803b0006074c12b812f00763fd481981ed04b909a61eb84e084bb3fd415e80030c5619e46568c9908ea178417e884d06b21f7c37087bf01261dcc0b0825d194617fc65585a70e123d0c0c48ca10b3e32542cc8b5084bb11d400185ff0b5232aa12bc03b0006083c01d8675025e180c2d386eb0c0e3fd4819867704ba35c46dd87791b6236fc12b805708d60fbc04986df0dc61f743e6877b0ede121c6ac83ce84bb00ec33a86030b4e1bac3038ff5206607b40018c990ee6329c6518cab04ae11a402b837d07de4182097c03b000604bc107c1ed193d074e0f68ca4825f00ec09781ed04b904be01d8ff50c0e07b40018c9905fa09ba01dc1d302ae074c01d8d1700ea04bc8048d1101ae343c6848d0d1a363df40018c91066a047c0fa8d07041e0264658803d00da1044859420f8306083a0e9c03b1a12015468b8075025e344419a8d0d0cfe19ec1b88d050146074c68f84750e15074e0518d1106ae342402a820703a610ac35c82b30d6d074e03a80a300aa1c2a01dc12f0076367c0e9900902ae09a2107c055041d09a66d1850b1b1a000c64f862b0cf2047c0fa80d7042a366c2d18269000e087c208826d803a01b2134cd431afa19fc33b8d6b0486088c4f185991b4908560218f3c83a700ec09790091b1a35f469580a31aae093c02a8003193e19d433c81f51a86060c30185a703a61c4c3ee872504d6088411185f6841f19d4813853c83af19d4136832d15910756111899e807704bc01d900881c301540e940dd8cfe19e480d821a80c7000c33c8cad1932324c2f082fd070500ee097803b0cf2087c0318181004a0cd4317862b0c4619d433d862d02a6055c30182d50b4e037430985cb09be072206ec15702a6000c64b8f4b1952323c02a86b503a602bc15c833c80c700ec33c821f030204bc06e80631ab9037633d812f007619e410d821f03160604012801d04420cd431586230cea180c2d380e102c203740ea86130b9610440e4806d097603e40fd811d03ae348c09f8cd483af01540e9871b0e261e7c3ee86f30e4a09a41ab8dc919d107560018c971926420402a83571b0903762d38181004a007419a80030c56188c33d8c9b1aa633c48838055015e076430985cb0e3610440e4879f00da12ec37980f901b9038633d867f06e2009400e833500e218ac311816503aa038430985cb08220724075806c81c3000c654847301c1075601280030c56188c33d8c9b1b0e142c30985cb08fe03d40e440e18006325c649908100aa0d5c7fc403b825e18bc31186750c06169c01d8d5d1ae207540a9815705aa33ec0708dbc83ab35c40c3806380aa360c69883570146361201dc6750c0604bc317862b0c4619ec33c862d0076054c0ab82d500c6075417e82c9007a184c2e584111f8a137c036817702f211fc5978a971e422a2a0eac15702a6169c19a8d511aea33bc02a850b015e0ae435a833d03ad018e097806306621502031c67f048e18bc31182d5000619dc64c8d671aa235d4677850b05720aec4c881f520f100ee33a86030b4e)) (q (ReplayFast.packedGroup 6 0x2204437849b1fc21da23c0c3b50b3d1dee341860a8ef31ac430547778a6614423b0c07100ea124c24e87608ee701ac20f476f8c3e0c1a3b6c6b120151c8e35187228ed70a7441647518b161624013473d893a095a398c07100e60c7419187308e471c8c44c876b0ea222ac43b852b0e791dae39188990ea221dc246860a8ed31d4443b473d8e7a1e5421987990a3e19d4038807500e617c42f185e90c3a205c183884b0ecb0c7434347618a26223a3afd0df06b91cf639188990a521cf43a888770ea712342b947518bce22aa39ec07100ea14bc2a3854b111e220424a85148e6f06fc15447238ea61c8c3a5806f08ea01c40a5816b0ffe059c392885f0d0a1d4440b827705e20dd2391c73d10be1c9423a875d0df63e7c0b88723064e0d72391c7530e4601c403a82b70a5e1444455888f0bce1cda39ec7530e4601c403a873d056e14bc3af86fb1f3e14442aa888e8ebf1a14038806f0296059c1b8852d10ee17bc13b88168e9b1d3445047538ea6212c33a807100e61a1c3a8881706463dbc416885f04fe1c941838755a1121bea3a9c6750d0e0c7440b87518bd222aa3a6c5e511551cf60388073064e0c141a1884a8e6f149c43b4731909620b4396c27f060d1cae139836c8e4b01c403787208e471964440864f09d222b2390c17102951c7e342845e8e3b149c12e471b8092020a38cc43d08820e1c7a747178062027c201805e8e2b0264225803500f91c4e374805c8af700f404145758af61a042ba40d985720362388c38509ae0f6a379d05d0de51c3e2c886368e1b0e441c786368e1714ac22f4709893612c2383c28505510d961b286868e0b1964352854b056d1c0e02580b3054a1bf608980d08def3ed41ad46098c121a1a378c0950ddf00ac02d46eb8a5a1a1a373c49b1fc11b962b184808dc740ec6c584808dc309fc18046df8a5a12ca36cc29b1fa21d641ad401981b63d9400c46c588b6020a360c02507851afe34186128d7b00840e546bb870a0f8a29ecf610395035e29e80d68d7302e47f046b78916184a120c0470482020235ad09920751a7e36483388d3b417436a469b8a420d721c4c38b071218da34cc6a11e99188639c872e85a71aa433942cb859618a416945ff80de1b622fcc0551b09137626e84de879b02841e6420980de08222fbc2550e2917d633c8f8880bf014402f405b80a2016a030c05100c10176028805c83a301540e8407d80de01f209ac07102690f2602b83c8879f015c1e740db80a6036a06fc05301bd10be03a842e8bc31f543e445dd8faa1ec22e7c7d50e7915c63f086fc86631f3419845438f9a1e1a2a0c7cd0e1d14f63ee906c8a6f1f743bb45218ec21d7a28fc7610e9914763b087368a371d84382447f8f4e1e9223cc7a70f2d11d63d3870288671f0c3dc442d8f861eca19ac7e5066910ae3f287ac884b1d543d043cb8eaa1e321d1c7550f010e0e3aa876886e71e7c388436b8f821e721b0c7c10f110d663e0870c867b1f7c3b243398f96188219ac7c50c41006635f801886631aec00c40d980a6036218bc2a50096046c0684313809242ba188c6510cd50bfe33a8fe28593012c7c242c78cea1a7a162c6750d350af633c8312857719d434c42b78cea1a7215ac6770a3909be33b851e84bb19dc29042578cee146a114c679062d088e33c83108077108401d421d8ca23f12109c38d07b5000e0018ca48423000c64d420f800632620ecc003192d075e0018c9283ab000c64541d38006327a098c0031955045e357857281bb194c33540d78ef61212049c6810d0a0db2046c3730d060daa01dc03702b600dc01d86750cf209e41a9403b806e188c31790b5006e055404681f70075018e245845e80770acc0318207007600dc33c836102c605541308327000619dc6498f4b19322e545a082ff06b61d643f0873120fe0b644ae853b14c1018e01b815500c6023687d81f7000604c46484063806e05540fb8003192e326412a85e100c632b201dc037058e000c0fb8c8e806f03746c8803702a200ea01bc0dd1b1a00ec04680dd025e01d4096862f0c46056416782070cf619fc1b6847f085600dc7fa81e9058a024c1628d7b1a52014c051835720623fe2049c07502b233a4678820f06ae076201bc03b025a18bc311815901ba0b3c103867b011a19fc1b6847f085601d433c80d703a60cd401b81171af6075c69490190cf2028c1ab8ff901262a14371820b0f9a335c37781d483af431401d411782b233a467880a32231037601d81510076023406e8003194a07bc6ae81f51a92060c6cf833502b233ec02982b903a21c4c3ee87250c5e188c16a8d83025a081c33f867b0cf20dc469880a306ae2a14133820b0442401c6b840dd83ae07bc0fa815102b2035c03a8675006e355c6958d7d1b4a350c12780a3030605746d185f50a7a169c2d58603042100de33d867f06e2056406b862f0c460b540eb8075025a081c19a847f085610b4214820f01ba348c69082b90a6e44b438d879f0d8242a4055803681bb0cd40ac80d701ba431410980a306ae045a06ec25d01ba08741ab90791ff1087665d8d3f1ace08a401986d88427035c6a98cd91a7e441c0c1901103a9083e0ac8ce919e233ac05183571ff20884111900719dd075e001867f0cf6327c64d815104a20dc40eb41d99fea015c4308cf90dd61d4a0ebc07502b2) (q (ReplayFast.packedGroup 6 0x367e3a28f289b3b0cb48454d9b837616926ccc1bb0b41364e0dd824a9b2305ac48f4d8f9f320a7a6c6c171029136265e48d878bca2f326c2c06b0245360e32782b69b0309d43094d7f94ce17945354d7d82e23a6a6bdd0e70d1d08be10b8026801302840044033806608ba664c5291991060e01781828a2b125428a47578d5e1d5a0d3c09f034d220618f88809a2f0cbc7df4209812a08222fac3190be9342e03880751a2e01cc00b8d0a9af319dc33c813d004611040ad803699c71a9c6714cd78d5630b2356c6a319ad0bd617a86ac8d8b01143624d77909235d603880730e5935ce038807509261274289888a9ae319447d14d6f8c4e19aa671c34719c535b669383c29ad718cc2e54d698c6a0b426b3c28706360af26b2c5510f81358e35282b69ac314a42594c878c9218fc3228c869a63389c1fa8d309abf127415a4d5d8c6e0e246adc58f004d356635886109aaf2cfc10f4d538312078a6a8c2391a9f01240404d4d8a5a12da6a5c0a3084d352626680da9a8f07c42d04d458cc20b526a1c59f1a8318c425b44258a5a126c25b422f845e01f21b4c53f084a1bd21b2c36906c934fe1058f289a7b34f470684011df134f61fa83e71c1534ee31885a29a73101c77d425584aa41a23f1c7e31f7534de3208d35a0fa3eaa699c03b000534c6203840b1e3134be3298f90801b1dc482f8f6520c6003406d4d2d8b0e1682695c6310c4a138219dc25b067534a63588cd88b9b3f4414f45c98b9a18942e44d278a5a1e9a692c3f51df9348e30482009a431a8c34347b1893614b43d84d1f8c761a3268dc32d1fad10be1be842e9a331b1c1314d15867a1b3a3d2c5270f49344e17b82d28db309f436c4d118c9e343e350866a9a1b040c6ee4d0981f6377207ec0fd0202041c72b40fd9cba03f47334d078c0e0802682cd051e3616ac78e4d058b5a16c478f4d03865e3efc680c35b19ff14843f64cfd833a09840fe4cfb86361a1a67cc31906e133de2c385ca80131b4c3b883f10792002402e4cf58cc21c32679c6310c6a066a678c28d19df0c7415e4ced86f20f9c1e44ceb807a01b2674c01f004a3cac25a4ce788ae33961c3843899c7196c1624ce1894a337e1ca86369963013420e83c28323064410c4c938d4a324c0a98cb099bb143c66dcfa10295336633c83190d0d335e3008cd58cae0aea669c49b19a3198431b4ccf8d663db2666c3e30835332e33084de993f196c1a38c9e999312742b581510569331e2c3859e998b198426d4cc38516031c1574cc1874e0ee40134cbf85da01ac0934cbd865e0d7265dc1b7056132e62978564996f01ac1014cb59dce393c1128eea99670c9c17fc65705fd32c624d854b0cb2137a657c17d06e932b60358128995701ac1eb841a995306fc2d04ca79cba396c0a08e2e994b09f4060829c84d319741344ca38fa23f4486d450d88521432650c64d1f4d327e35382b6993b14bc2874c9b8d5230b264cc2f71859325614086411929325e7ce87e8992b0c0c7ce87469927152c2bb4c9189460972647c02b00ba43cc1044c8d8c820a0414e86210581322e320828106523eda616c6530cdd228619088a097631a141ba46ad8ca61ab43374b998cb20ada5abcfd1046a0a7a59fc197033218da59dc5270f81069e04c80a31b9d060e0c181a6965f190c3474b0d808201b23f1c7e30f9d2c2679381fc8e271c4c1e44b019ee6143a281c503157f0f2c36b4aa18a1610ba54cc6ab0d0d2a366c58482950b1d641ae442780a6109a509c04f004d22be2c688ad8cbe18da455cf970eb5217e0be852910bd1fae23f87ea914309cc1ba489985e63d5a447c1b70551220606682eb055521de294868690df14a425847ff8caa19b23e0c4a305691e7629487be8ed30ec42cf474d8f821efa316c7ff0e9a18b41da876189621cc6318859e8e4712747f0462d8e6222b43548761017e1c8c457807100ea01bc3b488990c5a149444787770f3a1e6242fc57702c60dba3b4c5290c5b217c3b486870c5a12c242fc7690d0a217c430c6270961217e398866b11591da63b483bb0e991d863b0886e909b1aa4343484b8cd620ee31285a0905b18cc2d147618ec21ffe29687688ec3205c4478723115e12cc24d8761110211e429c87eb0e4622bc32286270e6222b427384ef11321ffc3558f310cde20ec17a885f065e1a4240bc525093a12ca398c7310e99145629c85149017127425b47e5865a0c123f0c1c5055d1f7e17582b08f630eec25b47318e6221bc3d884f311311f7633084e48fab198416747cd8d6209e430647cb84f20232398c7b111321cc427488810f930ed43e2c49b09691f0e1da84b88f631ec429487bf0f6214a43e0c6af091e055c2b947bf8d5e123c2be47b984fa1ece19782c08f6321bc39884ed11021eb629487a7893612ca3d2c31f0d0d1e8614282ac8f0f0eec2d14731817e01c4037873102991dae3a38f9704c51cc6398888f017e01c403a86ff0df63e5c7cf85130c3e1e1c3b5479f8cc203b416747878df6422403880730e62223c03a8f9f0a26187c183884b0cf21e1c44c87978a520c6c3cb4731893a1cc23cec51b02991e5e35786868e631e1c44c85230cee152415a86af0d0e054429180bf00e201bc3418579029a1bec8448731102e12342f788768f2b0c9c15e478d8b12167a3c4c66101da137a3c3c4e909e6) (ReplayFast.packedGroup 6 0x466e51186e71441466616f90d0a32f122c7ef50d18d6243428cac4e909ee252a8c9c1ad037a009a8c8c65f03be16341ea85caa31f0f5c20a515b8cc2456a8c6c5e9174d462e4fb85e918f94626035841aa30f058c35651858bda17944ff51838bda17944f250a18c420a72218d0a118d10dae218836b0a7d2c0632284950a722c0434851818a72345a8bfc9850bd229ca8bec295221545ee17b866ca2f3345c7d79090a2ef14cc29a894aa2eb3ef48b9c8ab053945c61778698a2df184c0f98418a2db1c341f1516b894a06d205dc0bb01ed45a6252901aa2cf33042cf51658c862f2a8b1c3b90b4545862518daaa2bf0f5c20e515d83ba172a8adc2e31fb5456632f83d70b95455e0b9835ea11717a44c75085a1164212898c0ed1a8922b62c388aca23344c488c51558382169285ed0bd18c1454e13e8641057d45460a98f4494fb18f453e514fa27e088a8a6c4f709e6235a8a5c4e9146d45268a488d709d628da8a4c4f509ce236a52dd14914ca14c452d51498a6a14cc5285145a28a237c2788a52a28f0dbc0f88370a28b13dc27488daa28744fc15e49e1919e13ac4f0514189ee13a4279892a9e173c2c27884f9178d3c2e49784ed12993abe7578f0b0ac63ac2757c55f0aba3aba89fc293052a009a2fac5f522710d0e1a1836ea27b254c214893aa277110423251398d4e0d0c15b51378776416a847d08f0bce17a44eb508f940217bc613508da11e423289ac65f03be161c2e3513393ca17bc6054d019a021a3a898c5e90bce2732897c3b5198d44b63ac835ea257419c20c5129846242426aec6571ab9449e33c802705263572892c0c1053d3bee24d8efaa24718ec3208af69ff33fe4872843ca2432bac2f58ac4a23f30042f58c3e9ff343947fc511d932a3294466511b82d6052288ccc150bde27b288bc3bb0b3d445627484f31799444e2f689b4a20f19e48834fff8a663ffa7fcc52d08820e4c7fc5111865e0a0a790c0c102d23c82887c65f0b1e18da886c5390a6630e2885c2191ee144262968d28a20f0a346694dc582e23712881c40507fe0fcc78751018a7230ca87fc4ed186543f6292849d0962205c87dc38721f301341e150f7817e3eaa87ac58b035e1682878c49d0a4a12c2874c58b03661682873c65d0c6d3f0623a8fc0a1cb149424e8139056943861ae8cff1f7d437605f8816a1b3179c56150d78bce2ff2866c1711979432e292849d2193013c3cac04b096d1e4e29987930fd21ddc7eb812d0f2936be6d782188c2317c41308610a18f0a3411446d9865e1b62862c1a3132936be2c58daea18709d43ab50bf8be6190c34650bd8bd2279a85bc48d087942d60b88f20a16717ac53950b18d5e182a215c42b0f9d42be13e864b066936d62c285f31b6942b6848823106b542ae32f82d0a153194c7e250a78bda27fa851c48d0af142862f489ea930f42544c385ed14e5427e31a8228a13719741eb84daa12f122c30550958bca17a44c250558c7a4152044c0470111424e0be8576a12309f414d4cdf8726337a847c5e70bd22752845c5e90bce25fa4e9d08b13a5306e18c828d067e0af24e9cc1b0bda17ac4e94c1b93ea17bc60d508d93fe17bc612508b8bce17942f489cea10f17b44f65085930e17bc5265083808e020a83fc275048541ee2f58ba6a0f3179c5bb507784ea40f2790c32f1e4141d68398c690bd63052839c5e70bca3042838d04f18f941468288ba6a0df179c2f28c1ca0db090c835c2470372020a834c5e70bca2de21cac3950b21419613a8fe4a0c718942cf5061840641762bd824aa0b70e1c21d50599e8e10ea82bc4ab02760ad22fac6290be941562e88668a0a7292c2f38a72a0a317ac5be504f8bd63092826c5e718393cc67988a80a09717ac5265047871a10ea821cc3720831794619469b8d361fb281ec1bb048540de2f28c6aa06b0c540ad8222a0673eec13e90d8a06301dc390502d8d6209dc3095027872a167a811c52d08a612c424f849d08811d9633c8764a043054c271501b8cea196431b501584c60a7413e8a90a02705c40b48962a02309cc0fd81fd05e201b26d6c3211b593ede2968fb6a01b402c5ef84f912c5402e27984f71261400e0628026a0030e1c2204fff8a6a30a27fec4e918853fee00f84409ff30e1c2584ff585be0b2a7f8c0b501a13fbe0a885769fd313cc2768c369fcf13a45e44fe389da30fa7e9cbe309d22f327e7ca6b09e629026c1c6a11b053ede1dd84b09f4f02fc6c64fa38266081a7d0c1330e593e2619382be9f0b12940134f7d8bca31727b9c5e518b53db613a824a9ea3191c197868e9e9f190433447538a561abc3a94f4d84c63f4c7dd4f4b88823d1e1ca83870b3d36e610f81991b71369e6d387e89e7b0ec46634f31865e2832790c6c71f553c7e3e886689e3b05c40a74efb8ca6136a77cc34b059d396e100823703fd38be2e687d09c4f009c14a8e0b894e18da3eec4a701e61f726e5cdcb18e137367d588ab06bd372e2998c609b9313a452c4dc7814e1b426e2c35f21be19a26e1c5e5173537062748a549b7f1a043094dbd8bca299a6ddc72d1f5a436a163c6a3058d36e60c585a09b6b0f1c2d94db38b0a17cc2f14db1865a2d4a6d7c18b0b4536b6139824a9b570f6c2e54da9838e168a6d3c7d31f75356613b8d589b4b09d435b4da38baa319a6d0c1bb0b45)))) (q (q (ReplayFast.packedGroup 6 0x1ee64d589c90f72275427489cd0a5213c446084ed137205e43df49ab8f7227544d586250cba27442e885d5139e1e044dc49d782f204a24d5c7b913aa26ac4dc85d70baa273c4e88cc71a5a43d40e084f909e623044e683ad20061eb24d5c7b913aa26ac4e885d1139e1f2485089d707a61ee44ea89ab13a217444e790f5242a400a3cfc2e302c61e7a850c7b913aa26ac4e885d1139e4284460525b88d2120a850c7b913aa126c1da886f09ee27324ebc7b913aa26ac4e885d1139e43d494089d709360ed490a84e11ef212d24ebc06b083633042539282935744bc4e9498f809e072a3dcc7b9139234bc4e682d3250225fc17b82e505e623044c789ab04fa34444eb832f018245d23dcc2d3250225fc92d89cd0d5619ac68886270c7219544eb8d61131e02fc13e82f705e623044d580d521421ee292dc2d3250225fc68889d71f96263c13e82f705e623044d580d5065e496a940d28113aa1aa494089d505de19ca944c6330b414a0694089d10ba217544e789b9076a3d221c5c2ed07154a1e8f5802701860aaa858c48f21614a1618d82ae822f14a42478116a507039c27042dd8caa0b72940cca913a50b7616e866c8b9716341ec85caa4ff123c20f527d819a12d21c5c1bf21ea3d242d082ad0716013406180268d1b18f42f9868ca4f718d431484dea4f32d1c1998ae0a4ef1a14259527582ee0d14046526b863e49aa939c19d24dd3e1e19082790d620ba47c391b8a4e3129c270526f8b42161c936c6030f990b5e16b8fcca4d70b5c3835269864209dc3588370a4cf0a0439083290df6422418147a58cee1e92310c6470c4149962858e84a0e316c42d58efc992f191c64b8fbe89ab41bc83844d189aa134459f5263898a47f2676c47719d94986238837d0791497e00f843aa4ab49543ac4d5f8a4a357a92ec6a3056d496e3228c97050549667d78262a4af33fc8fb52558e8a4942929c13321dd494613f8302800b001406d524f8c661894168524d8a4a1a1a925c28106520afa924c6b104ee1832923c08304954916191828505b60aaa004c46b0011490e07d91fc86871a9c1a151b9863e46e2031c52d00c5348633a8d20a4831aa435b4033813200ca4f7c52313dd30be18d8c2e992714a46494f2f8caa3cba42fc6b310bd0036029800c8e270ff4018805c8703040400483f11eca0e0400a80050e2544b61198b57225948fe13a81b7040548f6352857c8af31a942918578a47700fc03646578cae1a942a792398a5215da447c323111d48de0b18576a30f461c17f52358b3e43d4660523386461a1a86ac5290af943167ec8af19f32098a32bc6570a9e05546b146578cae2834313864f15ea19645688d61019a13c447e46578c9e2bd429486270cb2195c578923315a248d43e88fd10c4a48c414f90c5033a435291ad05509da2bac25883b5156d48ce56886a50cea1d9454a86870646283491882630a3a13b43ed84b1156e41541da8aeaa46302fc6b0475f8ebe19a2917c6a50cea1a1a916c6a50cea21da2bcc5470af10d0e18c8342a2e745cc8fb522b8c06182a654c587195148a62998fbea44f03cc1ee84e0a44b0b3c0f382d4a4470394168522183d20b4290fc6270c5202f290ec3bf22a9486e32f81df1b5548662c483ad0b3d485e10586e0a42b0f048aa521382aa00da138d20304e148460f582d4a41f18cc31282cea41b16fc31b520b9fa20a7c84252098a5e15da475c32d11d547e633080ed09c1479e32f85caa21b44348f38c54976747e45d95207887a00da8e5c4a5072d321e64391ca9a13087c12449ef8a8a1f024f0c9e113dd03f607e8def1a123752138c9b50bce26aa0eac21104e20752902c3ad093e12da901c5ef0bd22df2705c65d1c1548060b182bca3ff1a0c3064cd18cee33424c4c32f065a2622668cb0b19a14586313916099a3128c6685007809e167a138d00704e208941074c2f850e0aaa601cc2f180631228fec0ab01b547d60078036a20b4414168516ba3ea47b48b546c78d8e0a6a8f7c1610245280e8f78a02a3f7191c3dc51f996be0ca457c51f7865a0d728fac28519a147ce21d825c8c43424431087b8a3e3124430951d38cbe2c2c31b4aaba3a62aaa8a0c32d150d3c2e8a08f0aa3df32241058b5ea3db198470551eb85120a2c0134b0b851e2c2a85cc049217147a60b0812896170a440134aab96160ccc5554ef59dea158c74d51e78a6a30ba8f2ccc3055e0a2401351e38cc2129c14886369a8b058c2ac81611a8947863308fdaa3bf03b416551dd8c6a0b32545c32d065e2a2a8edc32d060147661948912a2ef45dc4ac85391299475e4b091d58a62255a8e9c32f065a2a5a8e8c16302c20b2a8e7c5cf0fd102de05b80b90c6d473613f827d151d328e6518fbaa39718f46234a7d8cd23eec53e51c98a9215d26d3cda71a3d1c6638c8f5aa38f19742e351c589c2058426d51c396c62a6c06a8914a18b0a7414f827d218947063558fc8a37f076c16851bd870a0f7a8ddc201161a07ea601c429180546e6174876ca31f123c8c751b7a3260aa28dac32f06b546ce2a586aca36333fc347469b865e1a6c7a851af8ca23e42365c52f0d9546b64b191ab89e230ca8d4c4e909ee253a8d3c5eb139546962f58a46a34717ac4eb51a18cba18dc6adc58d1ab5018e1d78062a2bb163c8ae519f89e225aa8cec3a9096d) (q (ReplayFast.packedGroup 6 0x4ce60228082905b07143429339105a0aba0dac4ab095206d28efd1eb23ea18da7edc65d03be3f6c8ef80ed0c6a4d1e0b184de953f2a2c54f53458bde17ac4f15343a21a31d29a0c52d10993cde3578f36a67b1abc43b4c0b8bd617946054f6d83723db291ac49b093e486a8aad23521ea1d4466091549f5f42447d78f509df303a41468ef8a42f0c8c8f25163877a35323efc31f0fbd35762c3916285b70a1416d80c905592d1633a849b0f4e4b4425880cb018a0f645858d5c95b32d1456c863d18a20bfc3208ad915aa0d445a24ad9968a2b6431c86a50a9e0aea5a2cad9168947b61eb81df0b912d1631d8b4518ba17946314f7d8b1a0f642e24b458c76190456f863d226a317a56cc63f0c7a190431d86190c722b646188adf18be4cf45328c631efa161c6968cc7033a013c0ef88eb035e172c4f48027161603cc8f6829b244a19e43978327242e2d1217ecef71dce0bf47484f7d8c763df299fc3d719ed4cf6320863b15be0b6431d863d18be190456f8639050a077c88247e186461f8272bc323036e1c1a56cc60115b130ae233900108c52b6631e8c510c7a190456c863f18560d443824ddd8046007c0684dd59baa395c0858ddc9bab041407f8dd49ccf189c31a82ce9a1b3434733533b89363eda99cc3ad078212bc8f253378cee149c9195335875e4aea999c3b526631cc425a532f8c4a1e02996cbfb0bd630ca995c5e913b14a1616084c51f7d497e2f28b4a8417082c96051418bd62b02481c5ed13e1070e0e180cf055d2406340808108c923ae0dd8d2c8dab23ac480832f0666240a1fec45524be021216bc31f05ad0dce143928480bf00c41fe805e80230dcc36a400d88d6040c1f684c7001a00448a0400d82060fb4263800ca647087c67782188b8716f42e18636a41b16ec906529199de064411452558aba11b499151d9813a043402e400d801a0f228d1c453092138d60f6808c89a31c341ee4199803a00940cc84d123a60f8a509c70d039107461c48a128027004c0e8405f8142017a6d8c51908811a5e34b8602994f1dac92843b3876601a420f4b5996b223242f78940975717b48d14b598bda2d562f588c095e7126c26f4aa784ea4952215d05508564a42549ce35194d265e6d88ba8924f249c4cb85ed133126de5538b5906522bca4cccaef17560ca45aa49978bda262e4c58aa506662c124c5c32f065a2a424c4caa7065e0cb45494927924e262c4cc8333136d249e4c489970652269a480c8eb23b2249a475c8eb1201399e6f781051ccd2ece6868e9a95572aac5d94b0395460ccc58152918b024a4281ac31d206927562f589d4a6530074041824481eb03d466553278d464b52992c6a30c05323e04a8c8ea647028420384871b160172990c0e301794c7e0b0815d01794506213800d002b00541e448ed82f215d2475c8eb11d92e3e196832f151d2ce6197914095a72ce45698329171d4c762f789c6a63728ec1318b14a2cb19148b253198bda17ac4dc4f2d8caa3cb298bd19305594c560b88fd8a627126c87347eb8fd63d4a988c27904054c3e0ef8200a61b10342e2530b876a1cc44375309876a1c22983c5290f8533fe67f8d16a60b09d4306530384f21d5a980c6290c66171290bd089242d45ce13f91729ad718a46b552ff869a431a97ec27504894bee190872aa5f31a0c6c04e2f9c5e3eea136c1df04ea07ec0fe82e319d60914136821e824f031407381269a8314b41dd8d410f0d4b7625492dc9b530f046d442498106092297bc58b03661e1a92ac323036e090a8d8c32d236247da879c32d24aa47da104d0f304114bd6320907d21214bce80b87848dd31ba493052f18bd62922977c13314711c4e0508712a5db19043af52eb8ae64ba60ab857ca5cf17ac6094ac78bd62b1a972c32f192d4b8e26f81570245475e8bb91d712d54b8632f82d49ce73b6c73982b91ded367e17490d08beb055c0a885f48a2f367c3ac43938726145c22052df8d4e0c841a3872aa5bb1c7496dc15d04ad0c5610b83148d83007436052d98d420c4296bc0bf0f4d4b5632c8557056d4b4e0fd81fd00d60be2900c15d24014b4624d91f8a49b19dc92652cf8a66347a966c685048d4b2e01e80848dfb126c3d384b1009a1bf2964c49b0f114b1e3d68529258b013425852c186660a04180450d892a143295cc04b0592034409d82bc9c6b4b0495c8e34a5871ca4135470785b21c1a385c48d0e154b060a28e34a3bb3bc42d68ece975b189c8ee4b078cba45742e58026954f2eb45838333154d4afe16f81df03f54af63538349056d4aee29684b899ff33fc65e4e359c7a04fc71a52b9828639f295bc02f00b934360868d0ca56b008406852b3815e036a958c0b701a14abe229905a84cf08941268266a55b43f412e52ab898e13f2954c40d20891bf605986fca54f00ac02e52a180364a82952c28106054a8e2ce898ea543008c1e1529f804a008c14b8388a53b237c46d853511d14a6e355857c9ef300fc7bc438d871a0f8a94cc17102d6246294bd297174605ac493529782e205a44b546e587da1b9294ac05300aa0b0a949c32104e6090a948c5d10b6d125e67581f8866340e4198849723f94a3e17890d0a51b148c2a382b48227044c945c0b301ed4a0e2928d64a50303b409450a1819a0ac2801c09f0d3a017a4d5c2e304f249d24ced0db1339) (ReplayFast.packedGroup 6 0x3f5a9dec1ab0372009a9ddc157276d4ee624d886e82932bc40a453b789363d14437520982ce48229dac0bd1ab54ece0c99130a763098412253af812e01f29d6c09d06754eae19492a4a75305c48fb53a792c617944b353a59262179449a4c2d85ca30b29d1c5e5184d4e86533817114554e7e2f8935a9b87370c5cf539d82ce45ca9cdc5450ea549d6251855124ea35929cac5f1270709843064c9180fe0342506c21f0489099e506868504ce1b9c2a984dc941b128c3428a0d19221c249a5c3a508754b7e2f28b28a5bb17940934a0d941a1a1487e84a3192128363428d9b07760eb450652dba1361e9a506c4a3087632423e0ca0d173e05a44b344dd89461f040ac84dca4b3496468d52c7827e47da953cf431a55266604193729317262c4cc52a38d0603723aacd8d0eaa403a93ac65902b2137a7f7c9ef0a8a3fba807c32d24a10c0695283012566403c12a4d578c5218bc31a8d56a4c74b6c12e519d86660a0a7b9cf7318c146262f28c4ea2c318fc31d8c30a21f4434632509b818a032c0135097989e17946294dc98a524e0a2dac6430b690036052800c84cf10dc96e40998132099a238c6311b9110be238842ea1271acc84950258d624d2a3ffc2e70ffd3df632e8f7c83870c8c0e1501f8a5a46720ead01f03a93de60888f789f4b0b7c96f418f831e4a8a798c095254d172e32e85ca9e1f03fc9314ced898233b2712c2e124e9321e3328c868e7b149439e4e1f89364b1a6e4c4a922c1321e31d8c869ad30a3c8874a818d52425a53fcbc517ba14d45e9436986d247f253cc319228529ce206849094d7012c7e1417782ee023206cc11d2475004e81c909d00260362530c04b01a129663138d68949b29341fa83ed07ce3882526ca4d08020fe47124a4d9e1e101c70f4a41870a4092506c16b02e2248a472c0cd0f4d0bd62e88bf0824f0bd44728127141a3e9453f9187231229e452085d114e628be9ca93328acf0d4415b42f59f4a29fc2b384f714d5049e2b38a6b15020bd429a8a590a6629842518fa514fe049c50684f31482426c2928a792612174453942f59f4a29fc0938a8105ea28bc2b38a6b09d213dc52c88e525922932506cfa514fe159c5358dc9273a0c9c7988a8127363e9453f82f5145e4bb41a88a0ca73b3cc49938a809e631a247d28a7f024e4e6c17a8a2f0ace29ac27b88e52592283479892eca7370bd4517856702e229aa7d2c6a91f494e461949390a7333f847e7c6271f893e9606e8a591f8a0bd4517856714d6193c32a8a81141a287629a939686870bc41a1436f8d4e0dba17aca1d05ea29cc7e78fa50f9a412e89786029f9f159c7e74fa5a6b23e9452c42f59f4a296417a8a410dce412a671c60119c50bd62b38a6b09e613d417a8a7ea31317548c38a78824f14bc09350b3883e1aec20e4fa58ace29ac2748a1d913229fa093c567024e29ac50e8fc509d229fa50ec1270ace29ac50e84e7148129369cb8a0c943b159c25d85590a4a189c8788fe1074a10ec3cfc15d04b9049e2b38a6b14b23e94472917b14fe13cc52086e7149a049c99790b2824f3e944728a5922f629fc2b38a6b09e6290424d90e115021e7c9cc8a0d143a126c2b38a6b272e28bc0358279024e080c7b0802707a60e948c45399941a2a042b38a6b272e0bc4517539782e233fa3cfcfa511ca29648bd8a7f0ace29ac2798a410936438496883d316161e7a870c0cb076e12d27d2ca5921c2159c5358fa509ee29fa870c56714d628bc0b984f714fe2a047e58a0d1e6243829cac3b5018a032c9c9c7510b3d0bd617a88e4a7230a04650538f874a12c29c6c52b245d4e2e2c38786a7130ec46cd538783be3fd29c2c52b0ec94e0617b8f76a6ef18f43344567a70229fc29493771482159c35784ed14b24e0e24d915110dd4e069c08d1311c94e069bb8a41270229fc69784ef14b14e069bb84f914814dfe0bc90a2a6ef1abc247856725d314a42b950938a52424a50ec6790cee081c50e813314c1428e357852b2145159e974848d0ace4ddc53f852f0d5e15242a7816314c210f45408037210a1d946678a1d145e4df6099832d1fad4ba629486af25d14dee1dd8cc6a6ef4ddc6888a80a6ef1abc344937714e6212c169937b03e218329bdc21d0c054de6357848f24554dde35785eb149a14ac24692e8a07b0c84139903c8e570c84358872aa6eb197427051138bca444a2dac5850be616d29b9c24b048a0c7410f53718d8a48ca9b7c32121a21db60aa876ca2a315cc8a88576a1cf161c873517b8ca645ea9b6c13302d20ca47ec875525494dae2f289c286df0dbc15b536989361e9c258804d07860e148e2516b850a45aa7dacfb5057d4d9e19392a4a6cb0a043e353638b2a1f1a9b0c2e718594d7e196828297f32fe45f384e917a10e062358380a2cf18cc148828f22cd4d766ee85911f2a0074068535b8d524c129acc349264d4d5e1d885a486df1a9c0ab836e9faf3f5c7eec7e70e8a1e447ee52dba5b604f29aac70d07b511862338527088211829a9c4770abe13041e492f309f93456089815f25a92dc6194833316e10e7e2cc80611a2a0e7a550c47315414d460ed91e09f0b02e47c24e359c6a3fd27edc2e31fb54d3e1768529019a12cc98bc635093e128498b534d8bd6179c63f534b86424932648d2db19214d263a881c50b45479619181c523c9))) (q (ReplayFast.packedGroup 6 0x126c6b4824480230664279801082db126c226401182da06640b7801127b245441338323063a0c845c881330a1e17542eb8b9d11d62e6a287c27f0d0a143c2ef84f9123a2d1455186411fa9177e27c891d0cb20f9424d87a70962031409e8f4109c21bf47bc8e8d07ea3792287cf4d174511362588f4125a105b60cc801102de09fc9ec915104ce1a0c131872f1f3e4224279816d1e9a3f5430b863915b204cc181872d0a1e144c193852f0bbe0adc639416d84ce4f64008816f033213cc131872f211235d47e887591e66088425d86f322a21a142ea85d709f2199c3c49187089a49648b9900f065a43ac347816d02661b84126847b111241223c4cc6715c625948748244889b2ba44b58fdb18dd0666008816f27b2099c25d83230442066422686f30936098c7e887590e6a11fc23a86850cfe05c47d893a9262a053c1938789156213dc3d384b10fe224b23c4c6850d064c243738c0b15ae198462e8c09056e114465c444d83320c843c493c500224f640b782670dce098c39a84750e5e3e7c19087a917262de40998fd9029a157c22685108f5317ac2f28b7c8f130c84342849b26123edc5b085e716d91b0e2af851083334544190868503321b0c9848b668d8706648a8816f04ce1a1436181330f111e2e95392f88d871b0c0cc915104ce1a143c4d30917a51b0e00893d902de098c397908904fe0c0c193900f0e5a3e7c0cc91510d0a1a0c9848be70cb20adc29785110bbe2f8a0ccc01102de09fc9ec915104ce0c84341819917362f7c627813304c61cbc39a8f9f211211d418193ab201e05341938ae118da198415b852f0a2211343738c108333454419086830bd606645b38da516ed06662f5801102de4f648a8868304c614743ed90550332304c6d28be0833300449ec816f04c61cbc84485e522a2099c0cc813318a5066613f900f06060c9c17f8c7282df0c748a8816f0332186692f8b468333126c18e915102de3edc59285e7169505be18e83210d0a05bc0cc424589361e9c968909b070a12c20ccc4f315f61b9c9848afd0bd62c120c1d2c902c61fc20b7c2750d0a1e9c18e832309ee13cc0c180c5093612c4026817100224f6433f816f1f621d643ad85711fa21f4c0a78fab053a0a7c03b8619033a19a4122859703322a1c9e58b168333126c98483a5202a426c964819925a1060e48286e72612241c2f5890c82df0c9c24d868509621e9c18e801127b20c8c33f87f102de053c03b83d10cb2060c215cb39163d0f460628323063a19fc94f8a6b21362cfc12241838d0a0c74373930903060cae59385e716a1060e18e85eb25bd05be37f8f970fa63eac14e829f150e186498486690b2e4052008d15106460c743428011143213cc50a86e72612285c2f58a1a80234544133832300222974099832114520cac07c93d909761a1433f822109361e9c06284b1019605bc0c1816d07a21cec3ac87d106b610ac9e18a090c820a0415f8669049e4f8427e826b0d861e2a215c7511ab6299c82a8a6887a31d143c892a50606282430f8c9d0f11060e7e08fd882df0c9c19487f11411004613383230d0a00440b784f3147105be3739309148e17ac52f40118d060c8418e832327b20cac13383d10abe05c40b7813301f21a1433f822109361e9c06284b1027a1ea419387f1140a0ccc5198659253e426c53581930856138437e8f791d063a146f284f30306004495b442b893619fc32c832106460cac34287a709620c9c3f8831d253e426c34182b7058a281413380c5027a0f140b090e9145610ac3008a2c885719042e8842b0572398a3f8c0cb0936198496893c3070a18cc9d9909a8f53126c342832b09621e9c0658321064604cc33f8fd7146619643d484e1070a426c0c987f1140a2c2c8ad47f186420c8c09993d90c824a943a3874b0fa611d423c8669029a14449f1844d0fe11ea606980ed192a28121e8c1331fb21bec28d84751f3e42243d4875d07a21fcc2978533259228cc502865926ce0ada3f9c5110aca13cc223919a8fe31b9c51143d1a7520d741af832706521fc429783d08fe34b245cc8a1087a309841e8856486574544133832306424f6418e868326da234c3f887f311ba237c46a813302e2363437d851b08ea3e7c3d4875d27520d741af88e9064e0cac32c82b70a5e14442b284f3088e11a46e3536d8646454418e936d09ee28629b6d15104ce0c8c19093d90d0613dc5148a5d02d24db40998fd914121bec23a86611f3e42243ae835d23ee0c9c53782b70a5e143c288861f060e47862ef8126832b126c3d3870921c20e949e1909b161606548f053e582ae4b229f1c323064228842eb85d5145623ac51653e18bae175453388eb14d14f7e2f38a4aa7bb0cb486f53db8a663f5a9ecc68525ad4f4e34286830ae615f429793d2a7af06ec8a9c275191b1694874861306264dca379c3290502323414e872f1fa21ce4844875922a64a941ae835b049e02bc08180a30de6036a8a8c6830d0a126c9dc854d22a14f5605f87aca7a7059c67f53d186524bb29e7c54d01e939666eb81051cb1437e1ae90df1f754efe9df859ea76308149d853cd9fb2298a9e5c75127854f265a985e516b54f1e07980bca787478c66980d127862c2a9e2cb690bca2db2695c3dd1a554f0e1c292d0a78319fc6968587075a02dc53553bf8ea2071c2d24fd78266) (q (ReplayFast.packedGroup 6 0x2efa5b7c6a30cea2c763758cba8f531ea4521ccd517d91ea60a48b1d14861ea427b8b668f531a8c33a8dc716de04f4375924d0bd628d45dc8b0f0f522eda5b7c0f908692c765218dc70d4619d4919852d1a86290e07c9101029314a4351918502921d946e34149a33647845b78a43163a05a40609071029147868c28c930bca13c45e6519b8a521a8c33a92332335336e66d8512a337371c8c2cc9301f23f02181c2811fa21d1465292ef060541c6096813320e22f6a255c0cd095545d624d91a0a2a33cac259510197da402c5ef5071893a4a3280ac50b085d3fee0ad92d49fb3290c46b84f1146d3f065f68fbd926213c45e44fb597b624b42788bc49f5b3f442cb829a9eeb17a445f4f67a29628ea7acc1dd19e53c065f084e917953a9631892349d1b17ac4944e83850e0bb44474e7f863648ba731cfcb155d39362f789c09a8717ac6a14cbb99762eea68cc1690182346271bc5eb16c1379619189a89bc717a45fa4dcd9b8e302a38cc52b091a1c640408ffb08c5371e2f6936a9b1b14ac24686a325d5353e58b85e5163533066608bbb1a8717945df4cd58bca2fd2660c5eb1977179c5f54cb982c60aea444c171125d10d621a88889967151c3528576993b0ea43a046b9a6721ae40684c958c6a3582405c525101532367c886271ac10f2623583c8949f293c73b4c7386520d72615c6af24652dfe31a82aa91033ea417c47df86363cda255c8810fbe0a2c8c982f11462220431a901f13a50bae06688810c6a12cc296868105d6358418f8b7f09562e62605cbeb0bd227025ccc27923e112ae8709287074a12aa5bfc28911012dde1dd852d1a852cae1da866b0d021d82592c6a910952c7e05b84ad14d52c162c581890b4129761a8932694b7058c66a83529423296c5088a5c95e3316c2998c6a95bb12cc33e85c295b3010c0364ac79a4e34b41e14ab180de01d471b4a979d4a39340a08e8e950f04cc5804a85863a088a541c529097129ee79584b6949f13142638f06948f426c25a44a98cee12a2255cf2b24f912a631b84ab0952009a51cc631276928ce3528d6302aa15da518c323197528b67ac91c6942f13149594717849e027c7ba90028d3b027c34e8716942329bc29c8a52941f44046364a098a6614c45e84a059e0241c476d446f88de371a4eac157056d241e263926091bb3d9c9594107805a0274083805a886b12ec7858be509d624da217c42f086a498246ac52b091a118a469d3bf21d23302444cf0b12aa2f3c27a8c388fe713042628e748f4718a431985c688c7118c6a7845e8f171e2c60e85ef13ed1e2e2f689d48eab46148c5444d8d064c121e8c4a101a1099e1dd8d9a832b3edc318878683070a44048413da2a2004413392a30f461134191831d027a2d34342867f25ae315409985df04c62b9c39a84751fb205a43f9896882df190c2998690827b1e8c0088267254611340b78323063a1a140c1819507a204f498487a70dce02fc3aa81330bbe2b1c576475598b6199e2f58c0c87a309fc06087a922ea0ca456e413d82e204f40998add0f4e0ca405f8d18827b126c0b887a7017e1d542ef8af911fe2ae432c80c5096204f47a084e102a63de4333419583061e8c0088267254611340b783230d0a19fc0ca83d10f16257c96b86388f171ea427a8bda87a319fc342832302de065433087a70e120edc06880b701e61e2a0cac2e30329060e18e92a300221a140c1891107a213d458e43d1a6121b9c5a985eb1655060e18e92a30022126c22683230d0a19fc3d384b107a209f40c18a9687a31a143d380bf093612c418e92a300221e8c0b8844d064619fc3f9829d152e1cd485a8dcd08ea2d7c130814f0cb201dc1e847f389361e9c0c184b0832b06540b647f19f6a0d723d4c0c10c711e8e3d1845184ea11423d1c01125460c843c7cba90bca2eba3c4c1710266066237ec13327551136951844c8ccf39fc1fa8de2889b4544133832300220c74190868514da28c450f8171089a15c496b93cc889b00441918321063a099c8a8844d02de29ec3418a31143e29b40b88a630266049c3f390bf15061e8c2b2847d0bce293c96a850f00ee499c1a88a0e8a1f1a14615444d86460c848a8852f0d0600441338a6314da14cc5418659056e0c9c5188171089a2a12228c68303763232226c323063a287c09987450f220c0c182861f23c2144a0b7c01122a2099c19192a302de29b4531844d0a5e14cc3568a82889b0c8c00892a3063a05bc50f826714c604cc1908a3122a229b40b8878f143e28c4193832d05fe2a0a0b7c32100224a8c0b78baf0bca179c5d4937b16fd05be8a880112546197418e868527b2126c2268b4d02e205bc54b90b51f5637345af873504c2143c23a8911029e1e9c03b83d1096105be133831d254600442268b4322a22d340b893d90cfe05bc48886fd16be199c39a847508fe053c7a984f508a22c743738b2a8ccf126c33346fda546004418e844d02de244424d867f22a22d349ec850f0ccf0a7413d88ad2791143e7e8875919663ef2226d3d922a2004413392a3064211340b8866722e6143a333c32104ce454400892a327b2113431ccaf12629113662a81330bbe2b9c0b7844c8bbf3eac7d693aa8a1f31941318fd10eb232cc1ae444d84c604cc3978735211211d48078fd9230e4a5a0ccc3290e864eaa0b7c6850cfe) (ReplayFast.packedGroup 6 0x58c605827b053a0a6c05f819d1a4e09b44e94d4f893603d25fccd4f09ee2fe27d6c6810c193a9670f83c327712c4e58984d7198b058c16a4b1383be471c31880f494d729ac25b4afb82561e760ef83d723da35ac300879d0a9a154c6a2479d95f618c41eb8cc4825719943ce812b16263a3c7d684ed1fb10b360ad82b482570a643ce8fbd059a04ac3578b130a523a946b084b11bba01341e18bb7891a4baa589cfbd059a04ac3ce82e303be197c5db8b12935713e45e8492b9256175c4a7479d9f7a0b3409582d7891e1abc97481570f390b3616f827926de4afc98782cd13562c32166c04105be077c32f919105ae0b340e54fbd86a20bfa7daca3b0bae299a7d6ca370bae2952095c12b1f5a3a3c6bf4fad825613a474781270bca2952747c2d9145938de5c385e51715353e63685d717cd2fe64b985d7127104ae0958bf9208613dc4a985e5129d2fe609584e909e24e9a5b8cb71187613dc4ab4b7189d2467a095c12b1e460b8c035930f04ea2d968898b64860312745b8412b9c6e0b8c0ef865f0cca04ac7c38bf91bca3eb46a7828d02b6058c58a8d5f060246147474fad8bca44527c3c4f30bae43fa095ce37064e0b8c0ef806b261e07fc130819d06b61d647e8829f017e04aa166c28f068a0b32095c155025538de17181df01d20b2a6cfc2e300d64b240ab92809a9f03a41684cbf8a72346a589cea51ac221bc0658d5b24360e148f342db85c601ac0bc928081870b8c0358a9b05b62c4c01380c3197d350e0638026992f0a3416a815919dd322e1d2909a976f0a4491148aba1b622ac8754b718cee432c29e4b65a31a26ca589c06b05b62c4a516c1df0cbe0a1488242d7850a0b5c5168b3981660b42589ca9b01ca009a57dc1df22b12a6e0ed81ad03fd0b6e0de82da945b464c9354a159ea218448da49bf894a46824dec341229d1e6e1788b3885d30a1c174888e8c730ccc914853302663f72181c30317e9137624693d28957081c52143038bd2271212ac4dd02aa46e2103c2550d623f9c83883030c7212ac3cd820717a613dc49685ed05e24dbc4de420786661ac409993db0bd617942f68bb9040e26fc19086ea89570ccc5ef910127b612ac5ea8a3d195e205c39790f68c732c5c58a84f7120a12ac50a85ed133640941908b130c721e96299827d24521f8c7d687e6860709547f390710d62353c51686b106061e6e8128caf102e1cbc05f85ed26323eac3d2897c86071ac454d83330c822bec29786910fce17b43cd89bd1f0e0c0a57dd0931b923ed254dc3331fae14e429785eb1b921d4c5da4a2d866628b42948b711fde3ef2516ca9b17aa2c047eb8bc9144314bc6e449c7864e059c934479b8e8a42ec2f58133176e24b42fbc17d0af914fe2f689c689bb0c7c6cf4255829210ac7f390710bee13749e286410a7e09540b48171125e1e6c2978fd70d222f4c3f388171fa202fc066931a8f3709540b882810c820c0485d87470a3e1d142e787ed145a4a145e34301825a04cc6af8bd284ab0a04320835d21be33fc64582550fe21d642e884c509ee0c0229fcbdf02e214fa26ecb1715f62c549cb84e90a6617ac2978b1116262c3c29284dd075243c22fbcfe70c82052421586af0a52466c14085f716d21e6c2978fd70d22325c5b287e71fde205c7e891c3017e03347d58a208f371d4c71b45f7850214a4357855b0c821e6c12a81670aee14bc3f186910ba21f9c3f487450b9e4b0415f85ed0bca17da3cdc5290d5e14fc0b385770afa14bc0ae8fd717aa1274956453f8332350c54d447b8d5e48e212ac2810c820d7486f8cff2362322c0cc87f10eb2174423d84c502661d1429f92c10f36427412a457d8d5e15f2180c7450601466e3578b1715f6466c0b385eb0afa2c3a8cdccff0a5e17ac3a98b0ea0e30524838457d891a14ac2be5071a0e22fba7f3cfe71569461653f85330a722f1a516c2810c821cec3e887e724960b0482a868f039a034c5168be0a0e317945fb4fe78bca2ada657c3331e6642247df852f195e4a92746c0d50a72325a6a1ccff033214bc657c12d1abd2dc6292849d0d66424c0be815d0afa097481190fc892f09cc24b8dac96731acc6574abb8a5648ca54dc13317a928b62f88a2c885710ac54d842b16e22bea215c42b06522ce455d4c0b851a05840ae8b6fa5220b5258ec15905a9052668881488f13057464f41498f12371c0a487890cea1a8c19090708f530bc49b74789981619d4351814906422c7231cc327251d052652181490c720c746e381490c720c7460546398d4619d43758d4316dd05269e287890d4619d431c81491d1a1ea498c4e8d8cea1a8c2f28d430dd604f47e941498c7205246a189c18a9e4dfa31cc7890cea1a8c51e8639138217bc5dd87a9864a1baa31ccb170d461ea45ef8de5027a3a3492680bf0c722f52746cd27197537967f38bde8f532fac2f38d8d177505260a493a48f131a8c33a878916d217b46f291848f133a343d4919b1b8e0334351867524664914292852d0bd62edc5dc8b0f0f122ab28cdce8d0f522f7c58b8171181603343518323249a2f54099924503322ad2746c14912623a342f688be9d1b1a8c33a83230dd63a323d4c6a30cea14a4919934f0292371c49841498f520524351919b1b8e1d942f285eb0a5a2efa8cdc0f9220146162f586eb16c141c62f285eb0dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d48ac83508acf43d410c86a30cb616948e1931f0acd470e25780b51a424bfc192435186a248928b3c2df22570d1c64f827902ae023282ed05d03f941de228907685b71a9416d4cf78b0e33dc1c28daa8f73480c3dc85e7136943ae253919e81cb0eb4072478d876a01ac3c68ccc9ffb17bc49d4f7f9a5a364e87a81c1004d35b67958b6e94d73dfc20a40ef8b12162c68f40e58b0e0f046b64091818602440728757091e459c07786af245503be8aa865f1a5a077c0f880ee81cb024435780e51b02030c048852914d60394246808304ea11446c94d339a3e47925b7d09b1ac10396061809101ca1abc91592191ff929ae00d83c114d644aa072c0c3012246845b7921901ca485487a8f2b1ffa009c6b086af0432123421d909b247602d487586030696183419281e51a664cf2875d1f5218e0c9499e4b6fa1ea486490a802716163cac07285a10c56189499e832506962dbc6b04c21a1d630842f789fa96df02cc05a8b6e9ffb161c7fe921a94d748642cf86310c56189453540ef81de0b42875c5e70bd21ee2072c34521d5024604880c322aa006c87a8f2b076a470c0728f4922b212d28e1c0910186459c8aa8023225e0ed400d90f51e561e0431285a5244a4d1c8e151c79b3609d422881bb0e36092a8e1c5a5199a07d42cf85a5199a189491051b1a3362e728d5cbfb0bce30da048c0912322030c87a8f0b24324854795919f004d468687a82d9050a06fc2d082ad0b12347a8cfc661244d466e0b4817112c92e663588b98a323030c87a82e324324854795909b1616009c07291910179466698e8bc2a3230544092518d8bce049a8acc0b301a2012c895514f8cc2126c7eb512b8b4a41c62d083c10ea11cc61dd87311f6d3f6e01387511f4f0eac2cf4c198c06183a5ded21907762ddc2cf858b213507862c48d2a8123030c6638d2d177a3c2c02785870cbe48646d58b0b03c235b40138f2b213635e40484bbd8186331c696804f0b0e4dec7ed92190936334421c91d30cf647c403681df1a650b6e32d83510a9e0ada095c3771831030e16d8bbd018604ac33282d71ffa3f042ea8fa69ffb126c9e742db977a030c09582db1ace1e8c7d385d519813e9e5f484ed187939367268bba977b175c2e880c302561e8c16b8bbc85b714a416d816c93f327e42f78c1e9b4719e43ef4d67891e3ea435d877298a32e942ea8b68977b17ac5de4c2f8bae368a60cc5e71831030e0618c2f0256359c63385d5029231a43518c5120e6122c2968063075e369477cc38d2256119a6cfc6e720e5359e61780c309e6052427b84e91ace30fc4a78b3521ad359e27b80c3185e13cc0a48d9f0dce311c645c5e71281314652e80c2988f13dc4b749f393e617a463b4c2f8186175c0a485d10d4604ac4998da50bd617946104a579f2a478a499c5ed0bca27ea061c9330186295c2ea8bdf20e22e6c0958c2f12c605fc8d5896302d21b9c6088c4714ce0b6472b89eb00f6021c71e4c478936258c0b48c6d018245cc5a3828d188e1e9c342920101e9311e883829926b930be49980c314ae17545ef8b35185330442f38c689633205c64590f0818724cc0618b1909ee25ca58cc9330186295c2ea8bef1b3e3ff2061c0c3126646a4061893309ee402c24d8fe11282179c4b740c38256030c33c828d1632295c2ea893309d22f2459a8bfd0bce30fa061cc2f188e295c2ea893309d22ccc5e48171065a030c9ed8a55185243748b94c4794ae1754499812b1b3e4b2458b816d0a5e14949be8bd4985f295c49990710baa2da459a8b791827179c5d34be18bde30425ebcd67185e04b47d34b6b8bde2ff258ccd9f16d5295e499812b18ce13dc4b684e9187a367c2798be89267295c49985d102562c645eb89649633295c49985d102562c625ebc4f1186a1b9c9734b1989ee13a44a886e70bd6250a52bc12b1266295c58c85d117ae13a459a85eb17fd2f5e2f58c13166b122c1d7877296330b8c3308ef894af24cc2e8812b1b3e295c637812b0ba213a46234a57a0e224cc171806b1b3e17440958bd714ae30d40618a6916922c649be925921ba314258cc52f0a722c646284a578ba204ac2748b35065a030c52b827f02e2165c3634bd7973a13a45c440c3819a030c1d28ce89633357c0ac8151025124ce09585d10bae2f845f98b1909ee24ca58cc12b0ba2175c5f08b190cf20a342748bcb16d7198426892d0963304ac2eb85d117c22c642eb85d1025641c45b584e9179605b496485250a5e4df45eb514d8a461a1a889d3390495440618c833f2331434e358860721a543ae16f827902f60232838c3450f9a04ac16f8279011a055c64f860289cb126c2724c4f97de175463d4a0f941e313a821d2f114cd3f7624e852524c602d412e4fd78c6e19f42594fbd8d5e4ba2033c067076e106a7dac3a5072d35b679591d2883f0edc20f803f0971353e9a68c1e9a8713c427c8b109a3f033c6a14bf98a5a2c4c25984b10752426a589c52d093e3cac84d83bd097116362c786310b1a426c25945bd8c6216f42724afb893635b425a426da58a12ca095c12b15f63a3c1368fdb162645347da4b1395f604ac0ef85cb1c3e4ee41e187a38ea6055c2be426d825609b42a68d4f025509b609581df0cbe09b43d18b130b9109b60958afb1fb6077c32f85f10c022fe46a7852f1a3e1f9c7e885531a8a) (ReplayFast.packedGroup 6 0x57c0b18ff9141e0be41868d5f1e56420c8619187225e420454b84f709e24cb254bd1d7152d283e7958d85018a426c6ad83d51f69202e0dc8f2b063a24249de8d5b07aa0e941cb843d16324ae4405458d84ea0244332906104964b4c17c80832672019c2e0858c855f3ffc507400784ea06dc1258aa7202240a46ab84110b920abc003860526e1454e31886330c4a02f40b0815f056d449e9698f27048517d61a489b713e649a42fa821ea11f09d4191908f154d42de2bd81fca16b4b4c793932903c542969c491c6a05740ac969508f9e4e06dc82e508187ae19748e1506b8272419413786352401419609c825ca03b180c8ff5011a05607f27c3c275203930be12381ab043d30662458c1893e700740d59246936f0c84835929293130d3c484c31d0046006c09b91428f73180c9244761852a129c07881370179177e4c489b688c31ee4617812b1df2404488c8091185e04ac3dc8761202227cc3c086311ffa0ed47a491551b5e118477c921908763e1c517914509ee13a48ca9333123224244798133017e177a7fecffd264d4046247854f1f793ff632c815f1af91d8609587b90d4627cc3c083b50c4a16941a492bd02ae451c34287609fcf17444a74f878aaa1cf26bec55709bd118614a834f026e08a21d8c48b26ae0ec43b486b721c616242304c85869e4c9a3dcc12b185e4de43dc4c7798f6179464247b9985e04ac3dc8ef9211d1ee60958c2f1df2024433289f30f02455487a83b50ec24ccc51786331e921a1405a910b24da0be4048835302fe1ee488c8c771af93be624586e70a5a0ebc77c8062926724cc63d4f7d827645f27b1c06b05e2354e13c82031aa60802778c3b7074a47aa286cb271666143459e4dc98cba0f5c6cec49b23892e065c08329165932de0b1815f09c51f7e33c87de98ef1b5427b8b8e98a331444c985e5132931462f485ed15d5313e143831b1ec6313c0ad8f8c989f0a1c18d8f631f16088a2c6cfad0c1e12cc25c858d0c4e4c32617c9f3225e04aa5b7d0a501252bee2978cfe93e727cc4e94a3f85e232da4f9c1870255175e32e933e830f122c1d780630e4629aa095c1870256175c04882f586462a9c0db82751e4e092c0fe81fb05da33aa095c12b030e0bd451f85d1147a30842eb42f58bae30842eb812b030e024457d8fe705ea33040488665040e14b488489f285eb061c17a8bea93e705245b785d1189e2f7c62884e917924b5c85a45d7825624ac3988dcd0257175c4f986af27ae04ac4f9c18713e6308613391c693e713cc61745d78bae061c2ea921521ea3cac7db8c208baf17542eb818713e52fa607381e096df17945f44afb8d5e061c0a4906482571abc2ea85d7030e31dc13a812a931b2adc2f4898c8863179c51a4187886223ac0c34aad8bce2ab20c3c187198202440c384310cca081c18e8679267a2bec21a8b6f0c6a2d1c5894b6f8a5a12c4259826d0752426c89f8b47842e40d257dc52d0122061c2188665040e0c7432e849b096212cc13683a9224e44fc059920109bd26e61e083ad004d10c6218818726f624aa4cccfdd102d24ae2fc89b90bce270a2fcc5e90bde2efa218c1871b990dde1d682891a3d061e21888eb0862061c29486af0eca461c57d8377035606e4795892b0122175c4c5835316de21bc1c285f903ea102c1f98e148bf3262c1a983f31de10dde29486af0122461c3b2835304ea005c6e4866506ee17e200bd233154e005c01b45f98bf20be49b981dd03f50dde35782750c260ddc2948b47004a007c4cc4b4787b62d1c8ae86c110c12d1e9b9909b062612e257dc6af0a5240948168ccf216e00dc0bd9236830f10c44758431030e06dc21881870646330c57d8679050e070c8ba8f8695f710c40c3832304ea2a9c8a9824b2052084667581fc830f061c7c3420fa27e47b401341d986261d04041418783b210c40c3865d041e06ac0dc8afb168e08441ec85cb08160fcc0f381e91c192d1e21881b90936197413a80910cca0be48f3849b0cf244fc90691ba95f7197410781b903560c7433c8275012219947be8fad277a44fc71392db05f219748dd80f1240216f2107c31d04ea024433282430496085c2fc820f26d21bce34091f08bf30be4675820283b33e1c2eb8431230e02440c3898b04ea088433284bb002207640ce84f317362b846368a67168e47343798d9d027e1b1a108d09b15f5083e24d852d193a4b6a0ecc243205207ec2e581fd05f2019408e8afa830f10c413b86b1030e44248f8418788623ff4218902d204a061c811843c830f10c49b7924903ce09dc19086b106aa06ac0fa81b9043e091c04186eb041e00dc0aa81d90422061c84085f89ffb40b49498dad0922442403f9029202110c69108431198e0f0490c8587222e488c27684f921ea3cac5b78ffd1185488e3578dc98a9a3722910c4310b0e445c90dc4f3223147b609b93209f7312447dc492b89da13e43d1892b0cba126c75291e787b247128dad39523692f865f089eaa3cb13cc4f54431886247863d189d2886313cc2eb8430a387136c0b09374a34317a409351918646454a8b3c6af06ed456635785768fbf1f7c4e95153836e3a0c1768aa71aae0aa21a8c2eb06a5030e6ad85c68123024406183510acf06ec351915286a3030c8d091910122196c33a9215243243d458580271e56459c31b85670b3a)) (q (ReplayFast.packedGroup 6 0x2a6c10b81cd1f122a12160c2c111be4514279849b11ae12c41da8d918bca2382160c6410cd21f447e88fab017e12e43d38f0b0bca0ed413542818c8219a43e7873905020ca4160810325d936160d985a28f8713dc27c84f10f8628ec5e392d71f551f0e98487c321ee45126aec4f70c8219a43e88fd11aba1e9c05f8fab1b79357627b84f1208130ae33b8523185534fe2c393129a670eb48f54d158c4e358a2c6c9450b1a309a679d0a505e9330e0b390a299231a8c3b24c8f8bca2ad245bc5e9116d30662f2891e8e3f179c5b94489891221bc341871f07264ba2605c9db1a7e2cca5f7c5e521ad2c662f58944935b26b42f68b8695632954652894e95373cac10b8cf2952f124c2594a6b8bce422a507c5ef132903be077878693e71d442d040ef81de35024dbc5e511f1005e19186af0a521d949178353002d24261918cc32692168c31981c29103486487485a5078234ca1efc3df071e12c2174c63505d107862c381e090170d2c60545bd8c4a16f23dcc2d91535081e33282068d2b029434a4381813a0e023cbc54d11d91d3e0a48bee8e2f16247d3471580e22ac2185c30b1aad1bbe24f901e8dcb1914942433181620cc2356c6791c4d0e7e3299368805f00bc1cf446f84a611ba34ec2df1c691a5623586e48bff404c6c88dc28beb1abc3b2435789f20d5a18fc4f909da254a18bc31723220c7a2e0c7050a96057c93d445f803e01fc026913a863f0c5c22f81b7063e0dcc14383231986033c0088d5b0336327468f458d958a11860b48cbc88bf0c5c13a831f062e06dc1b9832322250d4621d8fdc8513223c144821f154d0c7e18b8323036e0c7c13a901119d6092a18fc187063d0cee1d7852d091221bc22f849d14d50c7e18b81b706462a9c13a902920b90c5e6548e8f062e0bb4230831f21a20d048dc82ed063e434419d835088c30c5c1768c4f062e0bb48c38353000e249c77b444d82aa43420eec1dd10dd0cee0ab86ac862f0c5c19d86790f2d0d5e276891886770c5c19d866505ae081c27c84ed12a617a4461433b8a521abc32e849b1fde37248e283d90e323a9218bc9d3030e373427c84f3274d0c3e68f919305610ba61448d1f22c647aa166c49f236d07761db83a51a3e3cac6b0419b83ba066a135d1a9235908fe3418242810b08fc042425b81ee4a2c2508d60849f43c4391934b1331066e10b819a80230044795420f838235720d3c281060d059656784f111f104de19082730f3504ae24f886e812f0ebc2968fe1266a1c8c24f84a1192244ea033c97311f20cbc48f4011842e3d62003c46100220c8c003809100ce19d435186eb211d019e048812b08c2001c00882751832423a009c3b50b490046230800704ea004430993250c1d00460958461000e122c008832104ea17d43dc40118256122c23090c304ea001c0488665238e04dc85a81b903563cac009867f0d0a004418684b305d23e5405980b502fe02dc33186930d2a0592009c4610cca0244095800704ea122c09b90b5037206ac79590830c0a41b49268f270c06087c21e8ffd13124ef41d28013040201ac06884b4802704ac23093bd074a0d3c17d8689000e024479381ab037209d411083e50cca0be40fa80f900ce345418b820f04d6069c04b801300560254127833b1cc9004e12d8df71be637646f687150572004a04bc1a7012e0b341878c8f067639bc2258e70861f096c7038e051bb600d422582b9275e004e00986dc834f0c3c7188e3b1b9e069c19d430f859a38cc9d68dd084d70c3c2268251034e09ac1ab87291bd64264377444d9d9a37f42268eca86af0d5c3a7430f9c72390c166c357034e1d3a107c00701223c9c2308275044204ac1f2858d041e4804166830f012e17040158c8f049e3bbc2258eec849f093c80145c180aa384c70d8e171c0600d4239844b049e17fa187ce511c96374c127869c859b3b7c7238ee1089a3802107c00701223c9c18782cd041d16366f88e3f1d5a3aa4226c44b191d0b3609584612186471c13a822107ca0b342e88c2909d205c45c342cd859a113438b81411d1511360a08de6859b392c38b8dd2841f3a6472381411d0d04de230812b0916001c8e38275012219943068fad23fe19ec351912713e641b40dc8f2b061a3c9c25982e91f2a0be405b82010cc6104c38440679e5612d41d2820e800f04ac0c3846104ea001c97c80671f0e04dc0db857b202104de230812b000e4be413a80671f0e40b40488665210640aa033c12b08c2001c97c827500ce06dc55382870386330c1258217004e15ec1ea83a50831019e2308275000e183c309868102564be481690c3230e02443328067037206ac79582e905f23724186829502fe420c484813724020b3454b84f709e246aa186cf2b05d2034401383a514f50ba618684b280cf4b4c83085c11101001e230812b05d2001c033832104ea26dc4f9821e800f0c8c003406781220ba4230918706a604ac861866500ce06e484181ab1e563e1c342801109660c340bf80d11bba4a2c05a843b02ca3f742ac430da71e426a033c27520564b4c22681dd0b824dcc041857b00ce0be410142e98256118413a831d061a49244db82e9068227cc869880b2646092c31a808300924ce425a430d88c20c7413a830d036e0a1c0e19246861b0244332812b08c209d418e89f30b1a06e4836880b02aa) (q (ReplayFast.packedGroup 6 0x7160e29223019107160648017038a486c2c680cd13a61f24495458d800e274c842892b25ea067400941c58192005c356858d0c82001c33487db0a42126c06681c50f8a179c2f2907302e213cc65e92ed1776307c19390e1074a19648c391df0d4a1642356c5e50bce1ab48e38c108d5b1634064801709e6471c00386410cd21f447e8849b0bce17943ed8521027a4f7c6608dc502e24bd47d58fb121c2098465e819d017e0c9c1948243183e1f1417f8b270cb20e9410b85910d59163600b85e520f213cc2f38b7916c2234c062933288c3149498440c9802e11842c680c912de001c3e080cd16ed1f0632086690f9e3ccc0669335110103262c6801701921f0447e80cd260e17a42f3892b09da272247ec7c10b1a005c06685e7266623f23e0c9d30193005c2c6838b0191071606681c48193163400b80c90f811f861c5801681930bb4064862f111d16363f0873112461f8400b895d0b1a179c52284ed146916361da858d260d25764ae8a2f1ecd25e606280cb0ea1257627984ed14a5248e3f0800712ba248a4b7c1790af9257697a819d0329248e00387e11246190433487d11fa23eac05f92f5033a23ca491c6410cd21f447e88fab017e4bd40ce85e711fa24261da8d3b096923f647e84f309da2fea47ecbb509d22ee247bc4f309da30d2479cd610c621682477c495215d10c6218909a8fc31f848f087e10a52190423080070cd21f443a28fd10bea430c10384ed0bca29545998fab06524eac09f92ec8fc3118400387e10c8219a43e78f3311031794416c82d186613cc5e4482d89da2f7c888874e8fc3061c3e0c5e50bce30443dfc4e917f9122697b8b131f6d118600b8489071611823c6d0f5242a1c8e90c8d6c88c3001c23084890c8219a43e887230c62127c2508d930b411c8e7e885e71ac23edc05f8fab144503261918a31036e09d479b80c9248d12262448461002e033429484b30972127c0669069077a2c4c5b286a58362485a2c6c5290f7e046493f4489891217945c384ed16d112260038097266a41a204bc6410cd21f447e8809687170e2c0df9288838b20b40e289090fc248141e091ea88c33c8c00b8461225e1e32230c5e5173613a45c3443185262d1a0b2c49d23e5005e00b816511fa13c427c84f715a22adc57286e70a522b1498485eb15d50596218801702ca488c4918641000e19a43ed85210f824bb465e8327264e25e2218c641002e001c0b289230cd21f3c7998953063e13a449a896708622c64985896e88631c8c140895d230225e2140c6a50cea0ebc24486ea82cb059427b84f9002e190400382810cd21f6c2908431192616342308bf68b1b324c2948641000e19a43ed85210dce4c242c685eb08c231fa218c641000e19a43e88fd117c632943738127182a44642f5843118d10a0600b8b6d173e1b9c2948b7d261241ea0b2c4f709e2005c3208007171630dc14085290cd22cdc3e887db1fa214840b48ca5197a049c73f8c4a802f005c0b2888111de4cec2f388f091df005c440816511e613b447784e9261623da440c017136e059627b84f9002e0594440933b135214a49848aac93534cec2f38ac0910313dc27c84f1155e4c2c566416589f2005c0b28c8f0dce17e62f290d882cb17940b242c18bca2b8200bc017058217e4440933b118317a42f388c0910322047f583b50bd2230c2f384e91182231c2448f36910317a47f645f9802e0b042f485e511910b0600b84f109f213dc16088810a5217e499d9309125517e600b84f109f213dc16085f9000e0a0444086410cd21f447e886651352350c2f38ca5176a368c7ec49a9802e13c427b82c126162206995933b223117e616084f709f213c400b88810a5226b4984933b0bf226a24d6d30b16c522062f489b0858313e400b82c1153626b43208007110219a43e884f1002e17943a28c0b0bce368c5fe4a9b89ee13e4278801715360b061608dcc953727642f6826a935b190400388810cd21f3c79987d11fa213e44d68a9b19261eb405f85e51f5628f453b8dc91ea217cc5384a9b800e13c46ae49ad800e2a6a440c4f909e2005c4d685e516d20b0637389d2812f02fc2f28fab1455005e04b8017038a220200bc2c10a52005c3208007156219a43e787db1e6614845b38c930bca25cc68b8cbd0d5e48225b3c0170cca2d9c2f2894f09da3f025b3c2c1002e025c19185e70bca25047f086af1e712ac600b8c188583025c160801715622d9c2f2900b274d2d9e37387c29563179413542c1862e33ca00bc2c1002e025a160c4f709f213c404b800705822ac40e280ef0862179c5dc4ab18c8219a43ed8521156205240b48cbd17cd2ac66cf9040858313dc27c84f1170a0b045b34431838a0ed448442c18dce41e204bc43105822ac42f388d9012e235c27688db26763642558c641000e19a43e8852904fa3f5405f87ad0972179455893070776179c49d84ed12512ac67e88665156213b42f38fc1012e2502160c431000e0b04340852d27ae1f0e2f28c8a88631f0c27c84f10c82001c33285290cd21f447e88dc31b9e1eb4984933b017e3eac2184dcfa14a32947ec4dc38c82001c33487d11fa235743d680bf0bca3eac51e809727bd357632086690fa23f442f28ab08f8713dc32080070cd21f447e88a9b0f8614b42f38ca514912a6e27b8d5d0a5a41ca542cf2b0c6a) (ReplayFast.packedGroup 6 0xa844bc84b3082636fa001c88f0556347c7958c9d074a26a40448003083503de06380f706a605fc68f83a521e212c42ac86810ce6005c53b8aab13860b3475884eb2531223e1508ef112f10dde12d82a90c6a3f841bb87e184ea418239bc96902e224921bbc25b055218d431987811fc2274a166c5591872270c3f08e7684b726fc12d8287111e313a158c6772299096e158825b192a0aaa12dc2b10a5209541a980c7019e0b3425888ed06ee0f0c5188385070e096c01b87371532005c1a984ab142a2aac2778c031de51cde0a98cd727762394255425b856214a406382cd096223b412a8a6b04b63434169801714290dde1bb8736859b18d41664a6ba4460ac2476c3a911d928d61f58e9e856328d41584a31a1fa3f72158c25502fe0b4c53582b1055625e40de86350c520a2c8f58385238a29dc07b8a3094d7033c0638a6b035a06fc8c98f2b14f529ae06782a90c6a47ac5358a7b993a274a53bc017119d29ae31983770b4522264448914946b26fc91f4a31937e03f2511c5eb127d286e0ac815f057924868cd8920919f233c4bb4a1592ee179c4a34a0f98e214d46244a09a1da31724fac1f3026126a61d283d3083516f62f58c1687ab17a464143918b7a26a2001c3d5071a0e4433180030c6d270e8869343221e14c462649c18bca25c24dfcb0d00da00fc15849b78e1a13820ead03718e100ee7a08d30800700dc00181d503ca00ea4dac6b116dd26b62858e2891e723cc20583ff080a38824d4ce0b137e009a479c8f308020fe471548f39c46101c789443591e610d2440d1eb110123ce78588f292f32dfc25a496f8a5a11924aec1ed1ad5248e0828e6c8b5316a42d585ad1dfd16a676985a91db9233e2f488ce9213461453f8a0917cd05d604e817491fb349470848f391e613d4273895491e725a42778c3891db0ba48db48e591ca383c1f68e0c91cb0fd469c48819a3e0aaa416c5e515d91f864b480d515cd1f7e2f289ea8f831944177866e8f1b1d445858cd28f0f123491e46fd96c236d45bd46578d5e2eda308c4f909da253a0b2c49d02ca0e1c12e4579915e356c8e942c18c7a18fc5c442118cb6497204bc27503be08441254017812e005c5de82c0838b403c9638262812f025c0e28aeb0af22aa42f58ac50cae2bdc0038fbb0fb61484357848d0afa1d4c0b3852f06be18446d345798582025c0e28ae509d213cc56886e7156d0b060e28097158a283c8e381c5012e44820e2c017038a1e3404b81c50bf2179462880170afa059c04b8aa50a52001c2fa89c115de262c86f42279a8225e43c341c5838a1cc40e28097058213a427985e5159e1b9c55a41c5812e29ac8e385f9012f089c00b838b012e049c13e80070c823f5405f92f5033a07144798226838b089c3f08097038a089c0938641000e19a413e8fd5017e1f447e89091033a15e437e82311a82001c6e291188dfb27b46a089090d4b13cc4954579936a35049014227838a025c32080070d4a19a43e887db0e8a148437e87c10af227d43ef822716a115e60e280970f821bf435287df0c82001c33487db0a421f3c79987d10e8a17b44e989a50d5e123419493ab142a0d740998a0102ce15e44f247c18dfa190435280070cd21f6c29087d10ae2071404b80170f8231a40b8835d064e0ca45a882ed17ad1f063e080070bda27b44d2817127a11f0618d86790c82001c33487db0a4217b44e989ed02e232f450087058d461baa113c3291e52089c1ad46fd8c82001c0e28097024e09f47ea80bf0dfa205c38c89d28dfb025c0e286a5024e09f400386411faa02fc97a86fd0e0a27d463482311b891c162f689ed266a13cc4e146fd838a274a352cb65038b07148c88016838b071400b8489012e07143528641000e19a43e787390fa2049c13e8fd5017e4bd40ce86650a5a4cd43d386fd1ac24aec24983bd0f8e2a1425585951fc51bf632080070cd21f3c7998127105a001c97a852d04fa19047ea80bf0cd21f442ca8a970f8d1a960938ba70d4a09f432080070cd23f543e880bf1fa23584848849326c51a96296827d0c82001c7ea80bf266a1e9c79141c5802e46440e241c78a4632ca0e2c1c70c82071400386690fa23f4404b81271f5602fc97a819d04fa14a440b8d61092623cc32080070cd21f443a287c70bea16545a886fd18b1071e8e38097038a071c3528097038a071c09e8007024e4bd40ce86410cd21f6c2908665182a05c47d88dc5197a0c9c13084f3184e0bfc8938bbe8d4b190400386690fb614842f58c6902e23ec465e8327264e4d320e3c097038e134660a84e91801071e04b85eb18d213a461f41c5a38e025c82840c99a820eec97b81c714f5025e06481c5267607140648017012e170400386410cd21f447e8849b0a5a12cc05f8fab2129025e0e28641012e001c33487db0a42032400b86a50e0a13442be816706ba17944c547058d4a001c00b80c9038a025c2e086410cd21f6c29087d11fa2126c29684b3017e3eac2f28a1b274231ca352c1c50d4a1ab629585f48d4b005c74180070192071404b86410cd21f6c29087d11fa2126c29684b3192202fc7d585e5274232f453b4097802e03240e280970b8314b4472458d89361d0204bc09701924cec0e24097800e03240e2852d0936025c259454ba36a3d42268c54b11da123c32c91b30e0a19d42e084d1196d)))) (q (q (ReplayFast.packedGroup 6 0x23fa4c9c99309e213b449c49939356255a4b3cb210bce2cda4afcd1b241247da38fc71f171525160f085a0905b004c41645d783be175a493c49b075a467c3c6c3c1075a1e321a8c999102e43c41c383508f731ee427484f317a11ee63dc8be68d4b1a9488c482d84f20bbc416926f1f72327c1a3808d0d4e15ac30948c789361e9c13688c691ff1eb470f849b118f37748cf80d091030cfc10f482d85be0bba3f0c551193d1f7e170808d022a3fd23dcc4ed18750dbe1a3865b06dd1e8600190848e1f09cc80447079fa243da177c0170b4a34b413c801321ea078c17782f103f51bc60938ac5194a25122efc70709e6452a104c2090de110ae187842b078e177a383ca5309da28ea158c6af05611c1635982b08d3f264c2f78ac28caf148c15a42898512276a20cca4d0832052226ec38901090bfe3ef89ec85eb1d4425441ad835a278216cc60121610aa64af8429128d02167b0870e808f011c04242a38c6628e20e1c0bf16ed06c60e18323055206c4440419982e20662144c5ed16d506b60d684f709d2230a0d6c8c709e22762063cc6b02e22ea2008cc3709e2259a001c00306360a1c0088e57035a1c1a008c2890021000e0638003051228b40084289a30e000a0eac69f272103be0248d08818f000c16c801104aa0bfc351860114b5000e0018fcb000645c4008400381de000c063831b00221a8c33c86ea818f031c00880ef8006075472b84dc818f03bc14480c70eaa075400140ef80060b6407786a31b4a0bd2077c0ef054619d4382800281df03bc26ec0c70ea90bbe56c81fc81df03bc00141b783d20b2a001c2ef09ba000c7e581b68b83265c64044dda2e206de17780c7211a06dc19187e085df0bbc16c908e862f179c4bb42ef85de031c84642cd8d820e242c841bf82b6057415b41bd804e3e1405984de818f031c12a8e57002d033e7f9913a818f033c7a480cf037e06f416c87a1009a031c4f940cf862e033a0d6c1ad124d033e0de8091059a274c26e85c11df214b433082850cae033c063923b01021ee41d48465026233823dcc7b9004d195e3778fcd0f4219fc52b919289bb274c0de82cd0a5a3be432b8f0b019a4c5c26e478f891a1d0e29592ea8cc72eac4fc45178cca18447e044dda4ee3f321dcc1630fa90bb6040896e859b095416c801683a713dc4f54011859a074c654801107720bd2166c00305de095400b908d03a607560df80ee83a709540e9801100060bbc16641d383aa0954008835300060bb417781bd105a06dc19182750496430c67581d31e6e1352153c4dd1e6d075612a800305de004400b8aab05da1d0c0ea8c750cc608145538a0283ab095400182ef002e07543a1825500060bbc008801715560bb43c7882d154e081400b851702e60d743ac874525820a9a3c7c25500060bbc008801727911d0e12a800305de1e3a331cb5f12f62be40b987431e51145e47f851727510ca61948b8f16050e462f582178bda2732008c011072233cc12a801700060bbc10b866313fb41bc8274663802e0dce8378c7c842f0e4410b81b706e6347c00882870cf2000c17789fd0dce198c03149fd8722004417a46638cc6337a4a4d3451811183e29492ea87230a1c18d882d21ea249a008c287063619e41c88949036e09d41b9824b008a183c008920d03fa061c2bd460f8c1e122c99c4949995220b612a801700060bbc3aa4391850e19e400182ed072220b40db8275042e4dcc1b98ceb008a07f4008920c905b095418d82870556005c00182ef1f1634b43aa439180060bb418d8287143619e4177882d036e09d410b83731f5a092c2fa8ceb008a07f49008391086920b600182ef04aa005c4168da32119249e10c82aa905b20b400182ed05de10d2416c00305de095414380170cf234fc3aa43b9837e4d5c1918d9b21d20ee40418d088f832fd45e0842917b5085e10b828720691e3e00b878e871717ac4a442ad855a04340818dde855b37c40828e688557088c0ad8f708203040473c42a7905a2bd2001c2d300060e2c51a400380060a9c0df85a10c660ab2153c2d31469000e00182a70556004c0018a3106461a0c15587c104aa0c6c1a986850e9a249c4fe8215081e184c0f68ef702fe3bd48ee91b11d3527f612a800306360c8c15589fd0d0a1d34493817f06a629dc704810d1d350aae16980030f820a9c518804d146a43d403682aa946b0954001832304b528c600182a70b4a0c8c12a82d304b51f0600186830f8209541918ca904b5285610a92ea93fb1a0c33949bf878234ca4d4c9a906660cbc57e49a995120cb454e49a7802e42324bccdef146a3a721eac3d513f923b62f28c82872f189c312839691cb33ac69843778bca3182194cb4f17460ca4574430f95a62a7c1998a8b15fd0776881830f1e260fb4788400380060ddc0ee488fa63239321bbce83189d0c3e1fc83e71e31077614481dc859b005c55542ab83c607fa150cb2d00f6269a12dc0170ea9077600180cd21420aac0d681bf0c6a18a414581bd03ba0c3c377878a83bb12cc340866e837b095400b40f782d605a45d0400384b60ddc0d681bd00063cac0ee400386ee06dc627825b06ee09540d681b7037a0b4c00181f305420aac1668f2b01ed0b361bb81b704b606b40de82d3000607cc15082ab018e0c3c24d86e7074a0f4c87891c50c4a10f48e542a18c6a) (ReplayFast.packedGroup 6 0x198c32d836f068e166c342830d03b60a4405982ce8cc70d1416f866283b701a48a881db13ca12ca3cac2790f29279631389e48f2b0d143ca4a958d022ec23cac2df04020b7c39582df152a399c0ed80930f2a080a54ac2df02a60232545c1d30f151f2e1a282df0f9605ec7e584349513024479a4a85990217045438b5294ff29fc53d886e86c70c841b1906c94ff162c6c24a7b8c6236a4795430ba5a20f4c84d42478616091a3bcc2910ef129de294824487631ac41d84a6b868a198a52dd0f5243a3f6a525c5f3024d249e32f8cc703be33da072c67721e203944934a47844e1a923cac1cb131e1e52522c74f0a662f5251fc3ab077e2c2a518c48d0a1d053e7cc814e941f04cc53149f59bba1bba331c2790cc6407486849ed99be10fa440c2470496062c44049e58c6a44124cac291016626524ebc213208a11924e7c0e913ad272659f82489333283c644499583be42aa47bc04b03951efe14793508f4b3cdc4fa91668ef3129c9e3474391ee3c02331c08d02a64e1a2cdc28f03b644120fcc243205207e22cacd8b20750e661cc859a88df0d7c2378f528a97005c00380030bca152c26886630a5a049c8848f6f15ee448c5ae866925ea34d43e880bf0b2a1e9c9b28c4b204a1254631466389a214b409387430bda27b433180bf266a1e923a1c4d1091a1ac43a146638bda34dc4ca454b8bca000c331812709a2152c7dd87d10e8a3f443bc8ca51f564bd405f819d2526081496091090a5a2d2c4878a310f4b1e9c88a47798d620c8488490250dd62a547d18ada8d7b09cc51f46638a9613442468d590be2369c29787528a97000c268854b0d7a44242c986630bda17944c38c5105fe279419987a48d7b13448848fbb0f9e198c2c98caf18a1198e2f685e51349152e268848d0a9617c43bc454b89a23eec3e88fd11b4e17942978127214617b40be911c89a3000c00392dd0bd6074c0ce85e525ea2b12119c04b0d7a034210bc6c1131d074e00186a509a226ac2a58c110f7e26ac35284d11496074c60f8a5d042d074e10b809103a61a9426889ab16f2152c60881710c763eec9ee8dc50fa22c9c14689c9139e198c118823312820b8c0438e408a97000c35284d11356292c10b89ab0d4a13442a582db183d152e0e986a509a226ac5bc854b158602447dd8a2d164e14a44cc454b8a960cbc05f93d517fa205c6048539160204fc67f454b9f561cbc7e88f330eb21abc2a54a358d9e01824d5c0030d4a13444d58a350bce30fc2748c28947313a45994a35946a19e435289d3063a4cf251ac6a5042e28d416d934c946b18ec2f38217146a024426886a50cd2414c5168b50946b13440e986a5174d28b63e887db1fa21d1429081c49357000c4d58a2d03a6005c26886a50bce274c51a8c69147229746a74a3982e2001c9ee8b51051a272251ac00719261eb42948c7f017e26647a68b50945b13443529052940734dc57049ab83a61a942688c1292a74ce468444d18006085c4d5828d12a617ac04881d30d4a17944e98c1516fa27246138c8509a127260b8831d0c763eec86f8dc50fa20c9c130857119de092c09690309357254c2f582170bca26ac61389c914ba30024e4c4e9182926ae2f289530bd6085c04881d31f761f6c29089c8933317d44e94953933217ac4a98216933314a42f582170122074c3528fbb0fa21f6c7e887450a4217944e9812716fa17d40e28b2892a7179416d8c268de31cec7e885972121085e00b81d383a6461c10b81d31f4a266210bc6a51356274a0e9c21714061a940e98c1104f21a9427b84f3128228fc5dd46638ae205ac0608b57029d074e50186a5042e074c9b782f112a5074e50186a5042e198c51885ef03a62d62331c5ef23ca223a10bc0071406085c331936f05e216f427b838a8cc7198c10bc21726de0b7c1788fbb0fa23f4400185eb0bca1bc210bc6a5042e13dc2798a2d16b228c613c8a3e945b1a9444742178bd6280c10b4a1b85be4dba331c6a50cc525fe2f685eb12fd280e13c8999064236b4861813719d6280c1a0901094071acc0bd837093fb12cc13684b1254203424fcc59313f91e1e29587868337163c0cd49f3804643aa4f5c49f193927869978b2a93a3126c9a3453da782331a198c05306610a4e001853c83370a4c0cd49cd8b0e2fa23c4c78918351ae602286b8805f100c01749aba5263c9c13c90b71b59266635289d292cf0bc40bb49539852311c27b87c28023004427484f712a525264c285ef14951bf64a485ed234d039633b849d21e235a407246a59a5a0bba15ec28d163a0af2177c0130d4a1bf416d82ee8dfb004c37e86a5a38e1a924afcfe91fa51bf600982ef000623fc37e882d0bce30142768bc2905b312c2768bf68dfb000c177801311fe321c3578529105a001c7dd87d10fae1f3c3ed8fd10e8a10b47998521135626644e686fd12be259c2768b0e939b2df44af8b289333004c00182ef11fe26ac0038fbb0fae10b464385290bea24ac2768999180126ae00182ef105a001c7dd87d10f9e3ccc3ed85210e8a3f4400988ff0a5217bc2f38127139a17d41a889ab09da2c6c5b68cbf17b126ae4d5871e939b24ac27689de93932df460a93a916510596292816492cf259c0e28a44935707144b346fd8bce1bf438f4165827605924ccc5e9139236d44e849978936291a47fc52902da)) (q (ReplayFast.packedGroup 6 0xb2c7428e6d015e131c06d86ed0dea0cf41e5839a885f0e8474b805f08a63b541be84590d9e37fc1fa842e8d9f044410a450587ea141222cc4531daa0e8474b8e6d12a2131c1be805f26a6498476c87711eca05741fdd2b31d090e8602f83a108b20ebc25684530776391476a83fb1ed2043c6ff8e6d07ea131c282c6e91e610fee02f82151bfe0fd40a4815102ae054c49c8d5f1db23d148bb43a180be3b440ab815102a63b647428e6d098a2374676410987f6110c02f89eb02123b442c6874115de0f9457c84111bfe00c457e810f02c2057c74b8ed9175a157c8ec86cf0da60cf41b083a10a96141257ecdff0062017c7368a590252055c0a88ed91d0a131495986ed0dea0cf41e58aff07412be64f581091da20fec2c68aef07ca1d04221805f1da60de457c8e6d14b2131c57e8ed9002a1d8c3c2839b87362bfe2a5850095fb055c6564af980be043c57bce97085f4d4c2174aef87b63b4c1f38a8d80f6181626384c11cda10be0b08ed8821327ac1fd80c5019614b422183af095a114c1dd8ed5021204640888e97085e3d0c7b58605018510be3418ed3085e25461f98eda885f39b476984c706fa017c9a9807b085e3b648fc84e10a0e18a47af920109551b764a88fe712a91ae61f2844300624764367833d073a0dec8118ed487f7122c296923b02131a0c6aa8d2280bf042474b805f07f503fe001892280bf017c76b80ff091e042474b80f924761b7207fc05f1dae03e410a81091d2e03fc72f803f00061ae4491c0d1017212c235cc685089a05fa07fc10901fe3a5a227c04703fd017e02f81091d2e03e42278ceb00061ae436ece5f01ff03fc2ccc1531cd9113e0848e9707f7054c227405f87f6017c227c9231bfd017e0848e9702ae3b640a88e8507f639b402f8ed11c8a03e4021806d07ca103c2628ed3075e357c6728ed5089240521fdc109046b054c74b405f80be01f61fd8eda80bf391403e8dff089e026c0848e9715a22a3402f407d9c8a01f401f8e5f0212089674b81438286120a03ecedb044a39140f98ec30b32113c01a807d0ece0e8203ec44f006a026c36e823500f92b9e0a88e96844b3914764822503f5120e0a88e84844b113c04d81091d2e08942418ad188da1df60ab8ed8844b113c01a809b0efe1df43b386db00fa08841128ec7152e164c1d0410995a22b9c0848e5e95cf04346ff80f9007e02cc572c00301a10e06263838095a704fc7424ad1820639b2562c6d3207d2b0e2348ed49583416c76a4a3f897649824aec55d1db124862028eda91db102c76d488182ba3a121b6c88106d91f8e00392f488e302443f143bf8caa19dc6638f3d0b0e0efc51f863709522c1423845c58b8a25743038a4c8807100c49043d591da0f541338ab092131bfc23a8f970eba242414f4abba40e1a1a558cc230bce320a476c8ed18f1053e0608ca502d6053a450c2df114100ee01d88f2955f146421c4aad91c217ac46c4aa980064b72553c01d256928de28385589377009c58591be924f0504727490984620d7a2e3d135002d088e32382bf239e3efa0b2d25726bd01ee0b2807b044626ea15ec0c102d6431203dc07b16c61ac415e407b844626ec03d8bd10d460af66c393d71791088e2f48bcc80f701ec5e585c704463ebc557807b22ca361c5e482bd179e024433487d11fa20a7c05f890916ee2ed2484c5e717990af61118faf1cc5088e4938b1100f64594111868f1a021fb4290835d121219e418e8bcd0bce2ed479b8171178d088e4938b11065e2abc1118fcb033a1a246c38bc9179e02443528da7057a0c74484c23113750af629786791e6e43944844223865e2abc0ce8927162219e403d91651b0e2f2411189bb063a3f2c5e780910d4a3cdc6e28bc68447088c1978aaf064e06744938b111b0e2f241108a370b42064431282bc946f01ec8b286891b0e28dc5e44223924e2c441978aaf051a0c9c0ce807b22ca1a246c38bc9044628de3418fc9179e02443528da71b8a2a942978bc70fb61484661835e924f01ec8b2832d124e10a4347492780f62f2c2e3c5f3179910a60e287ec84170bcc9b74165800628da03dcd89124e161c6cc8aaf0b8e18045e88647179a17c44dd807b1622082c1998d7a80f74dec4dd8d2d176a022403d8d2d198e013c90c913f226e2ed433c8bcd0b0e43d47bf8f2b02ca18dc5e2865108522f3c0038e548b8f000c51b85c7179e001c5538d87179244d497a8aae954f2f340ce8d2d154d171e5e685c7154f17945e445c7a5b22f446b88b630ca2000c51b858711d644d42e389bb155e073413e8f8f0e763f44848819d034634b45e441c58a42147428f81c4954b19a47dd863d17e52a7e3c08434953b18943199211241d2a6e1928a99a27e08a2504c43b255e409a4dac0030649100e07c919b02d62e72077c04f01dd0abe50482af1885041608181051bf50e461c88be087d326d41f484031be92a5e0c58003039529ae17888a0949f0d4c01b44cd8b5a3a7a1e6c469088a0f3223bcd270e3500568179017099a11dc00a8d4894130abc50447f38fe6293a4f2d299129926d675a83f71be5042e72c810b01fe377a4b7c6ab15751f2e6ee80d116162ce23cac96f008a0bb2331c2911f350bbe9ab82ee8b370b7c8958a6a86df065417743478d0a26d2186cd4105dd0b3e83e829e83b71f2c3ca806905be) (q (ReplayFast.packedGroup 6 0x51472f40358012041c72f40318a0e3cea00ac0091cbe055c0ae800d95a63a5a004c009001a39b400a815302c215d200ac0151da602540048031006a4ee41ed4035802a3b4c04a8009071e21ba018c48f001100360068009012a02e4437400d812a3b4401a80d3002a3b4c04a80091aaa0034742803100b237fc01f800301a214a49dc84b10c4e18d4035935480b33a5c02c8129028239140228ff3267203444f582e9036100c63be800d1d0a00242ad805f098a285c37a83cb09f900360a8815d1db2131400a8ed3012a3b44004855b00be3a5c2ba80a91bfe00c404d800d0d9a1b4c817835901be05d41598355002d02a620893b900f5026e01891d8802b025476880090ab6017c1f3809b1cda131c9558785205e005495988811db1026e04a8ed106f20f9c02f815315ed0256257805f01523b4c04a8ed70626391404d8ed5018637fc30285048187030c0548ed3012a3b5c00484130d9e39b4263807b0a9a138a061c0a912a23b4a04dc095255e3b5a04ac0a91da60fb423580090ab6030c1c389eb1daa1c6c722809b089202542408dff0efe046482f8a3e81873b4c1f6819b023237fc05080ff01420fb423580090ab60e042408e450886030a08cced307da11ac23e80090ab6017c302807b09fa3ddc1d783b50f0a3b6c80b9261079e3b542d386dd19ca04648e4419b9da60fb4235847d0012156c02f84bb09fa1e142a190170efe498476a81c90a8a066a0e4d0210ae9066e21c8ce70886391404d8480815301340048385015237fc207806d0846066c76b89210f2e01ea0cdc0a91bfe103c1c2804d00da044400481c90a9a4eda054c0a91c8a013402f8d5500b2066c76b92a91e861974256836108863edc1048221052607fa1b0c4ad1e864aa432e804d0012355452086af0a7a1a1a0cdc0a91c8a02542218449208e3b5204ac05f080e3cc436b83a3012a00242ad848108da3b640ae8e8502822b4474b40a980be0c4c76b80a91bfe02842038595070102a61898ed7070a0134054802726723fcc0048d55081e01b47b493bd25362ef425683dd1242356c8e9819b095502a61c2804d0012156c02f8021015202cc73683611c8a4ce41898ed7021e108c06d86f507460e046ff8bf900d90e061898ed7267200242ad80a1080e0cda087c05f07ca103c6ff80a1021d0d860598e6d016a3a141c2805f06c20f942078dff1e621b340a0902f1d2e285c3be4361816639b405a8e850152017c21180db1eca1b4c0a08e971ed237fc4768f3081ff03fc3bf43378886115c561848085970c4c722410f8886115c76a84690dc504260ab8e9681ff37fc02f86b4815f3b4401ac3ff1db500362af850323b1002605f805f006a3b5c01580091da600347368921021237fc05080af070a03fc49780cd025228ec0b3842309fa1e141b0902f0da64acc79892b71b1e051a07fc03501fe3b5a057c1091bfe00d476b802b00123b4c4908ed101fe017c38986d707461b4c1b084fd079a12ec0574109806a3b5c01589211ed23a5c2b18edb05a6001c5f2400d806a3b5c49080351dae00ac0048ed302c23b642ae805f125e04440848dff001a084a084ced51db21cf45e9815924c9003601a8ed7080e0024769802b00be12ec26b8ed90aba24bc27e810f06c22b1474b4009806a3b5c1658109093612ec01a8ed707da0f140158e6d09c6138429786610cb200246ff8f69007e01b474b80cd0ac6003451d8be715660cdc13e82228013017c00483811eca3a5c9598482859703fc08484bb006a3b5c1f6802b00be24bc27e811106c200246ff4109806a3b5c1f6802b1519030e02f8f310dae0e8c06184c1098e3b6473681531d2e050434a8e8508922abc76a40c380be3cc436983610d9a40bc28284fd1daa158c2ae8e971db2054c55783fb1cd900ae06180351f52030c01a8773018600d476b83af0e36103c7228dff00be00ac08492551db104260ab91e881873b6c01a8ed700be030c08483b505960e0c207839b01fe258c4b4809109a10e6e33890b287073b6c02f8ed30c0a0b4c0038954859700d40618109076a12b476d8ed700be326c1cd841d00063de49ba82cb07062b021cdc71b1c8a12ec1f2805f081e37fc79886d306c203fc27e438388924ce472242cb9282251c2e8894282133b5c02f8ed121e210547c08ed5088a24fc07fc5630aba1df474b40c3806a14b41d7841f01fd02be1098ed4806b02bc24880c31da2042476a837b015e017c1f282cb019a4ce4722803508960e743b18383202e1b5c7988dff08223de476989071cd90b2e06181091daa0e6c8788ed1015e017c1658699074210bc722844b127e13a44a3442f815e4ce21d0d13d12950e6e1f28ed106f6017c25d87090d8a391401a844b073a1d8c1c190170dae49847988ed3082237fa165c05f0ab2475c76c4109815e030c878843c818702bc53981090826030a157d2f30a01030e68380c2821302bc24840c39db60b4c2e485a9000e2ac2057cd55021227ac0578ed3055e0ebc02684ad07763d0c9548f6b0dd604f414981ff042a03140fd860701850abe4f58d551da21d0487886270c6a126c337935514260f8c6ff8f3d059605840af8ed9175a0aba165c6270cde126c52c82cb0d723a5a165c15702aa3b64157c2b71386152c15740af8886017c1d08e97085e3b441f3837926a63b640b1815d02c2) (ReplayFast.packedGroup 6 0x9ba04ac07d086e3fe428c809f012a00740b18a98813f3fe4314809b82c608a204ac52700fa3fe428c8d29086e018404a81570a92058c2a9880b04522a6404d83bd0aa6027c00b81610a4e119c8338ff3076618cc6d583db03d61714336812101fa24da04fc48b07b6181c980409b802e1adc04d8fb30ea9026e3358434812b0e5433b85271ff20e4c0308d290c6e0a34047c66b04b501f6293807d0cee0c24343407d80fa3fe42aa806100fa10dc7fc83930432065c00e81910cee023c915816302c229e49708b3f002e19443aa408f80fa149c7fc8453072612c203ec5270cee1a1c184849d0e390186293831d20d60c7429386770d0e09d40308437277a0c74125823f00fe08ba030c061063a0a5490040619ff2149c18e906a80bf15446c1405b875a364a02cc0451fe101460938d91024e1a8c9eb88b6805b049c45b80071f761f3c79987d7085a18ec00b812700a2179447088eb03761a9417788e311ae17cc85f85b309da14bc1e2802d11b501462c1858511c223ac471403d8c62167425b4039804a007c0e5403584c217c4680402f9c3a0404759402d8fba296a00ac32d151100361ea8aab23ba3bda004c03d1daa0144006802f1da2103476b805900be00546ff800d07ca002472f802d00a200bc768840d1dae028402e86d7074600f492d8ed4805f00341f280091cbe00546ff802d00be28d40048e5f00be00546ff803d1daa0dec006802d07ca3b6c0178ec3067a0e74221844b21063912006c035001200343e24035806a3a5c02d80390ef9016e00680ae8073002472f80151bfe00b402f8061007a3b5401c800d1da20dec01a8e970d9a14dc5508482807301441ed801f001a3b4401e8ed50886112c061400d80a20e1421180151bfe3b6c01c8ed7001a39b41898e450816002472f80ab002a37fc02f8f310d9a40bc06d40399db6002472f80151bfe00b4028803d1daa017c23480a10812017436b83a3007239b4388895d090d00e602f80151bfe3b6c20480091cbe00b4050805d0d9a40bc8fe401580a200f476a800900b63b5c01c8385081e108c76d840500f6005422484771c8900560288039081e0e14211800900f61eb400a80510072103c1c2842300f6016c76b80090aba349c5dc405b80a2104400480392552349c3d68490807300d474b85990012397c768803d1daa0dec01c80351d2e3b6c1ff805b1c8a112c1ce8763205e3c3c3be405ba57615ea028c0351d2e054c02840598886112438d8e4480a339b476984c70012397c01e8ed500be47f437a877512a2498201ac0591c8a016c768803508861c6a01ac03500a2005476b85610a5e059c03e8575124221a203ec015006a3b5c2b080a5007a3b54239807501ae0164722805b1da2012402880150a5e00246aa807d1cda023c04d80951dba094c12c8ec91aa23b1a04dc0351dae3b4c1f6803d1daa0df482f80351dae18141e44095870a3d041ed865d0b72057c26991df0c6e03d40788ac7227e063414b408f806a005476b8561014a00f476a877f1ea901f60048e5f006a005476b8561014a00f476a8473090a1dfc81c8f0e80b700d400a8ed70ac200f476a84730012397c1bd844500fa00e4052805a80a3005401a8ed70ac2029401e8ed508e6002472f83e500a23b4401c837b088a016e240877f0ece0e72028c0511da600d402c8e45002a3b5c2b0810f0e3501461f2803500b2391400a8ed70ac2029401e8ed506fa014476884c10792417c3bf805a80a300f476a837d002a00d476b8561014a11cc22284810efe181482f83c8806b00d401e8ed501363b4400a847300ea002472f80511bfe04fc742808f007a3b5403a809b1da20054239803500a237fc1bd805f07ca10449a98ed2811f056404a403581360054004808f097600d46ff809f0c0a3b4c67483da813f10440544035802a00d404f40a989823b4a04fc0091cbe3c3c0068e6c811f023c73680a91d92181c76e825f013d02a6128809f82be3b3a047c08f007a3b5404d8ed106f6002472f803900ea017c0559243003200d46ff80591c8a027c764824d1d8e07ec11d9066813f06040f98ec3030a3b1c11c8218806b3d9436980348137002472f8145059502560048e5f02ce04946758094802b005476c4095828a391202dc3370e3501460288401013a3fdc04d40478f3e156201ec0b91c8a011c01e80ff1db2025474280091cbe017c041845508ae3b5c76883f90aba027c27e84c500b5027e0048e5f0f0a40bc787805b827e08d4736404781fe3b6405c8e45084237fc02d80df013e3b5c76484550152011c76983f50982017c18981d31da20abc67640ff8012397c04a8e85027e0422061c0831c89025604a80b91c8a10840618ed701be157423680091cbe15ec22184571da20fe407f84810efe40e478781591cd903fe0618ed7014a2b9a06fcdff0142016a061c0b91c8a108422a80c31db215ec6ff805b013a2b9a061c519200902e605c80591d2d02e600481431cbd02a622a80a9082237fc04f844f1d9102a622a8f8104261244158813d010d016e76a80091cbe37fc016805f00b6495476b400d8012397c0a981590019016e0048e5f1bfe00b402f805b017212441f280a900b902e60048e5f08aa39140a2822480b712340048e5f1bfe00b402f805b01531b3480b92af1da233b48238ed2812b057476c40598012))))) (q (q (q (ReplayFast.packedGroup 6 0x3e320a1c9011fc904fe2cf8108827734b418641259f9604840928cc70b4a067409f813b138904fe0038aa50fa23f4486d8b1b0bd2266a09dcfcb1bc5049609083bb1255048687a821f20ed0466084898d01ea03f400b8ab8821f02447dd41099976043c55a810916d2046458b86790e9e04841538bde8243046458b8cbb00c2043c55a810916d204943a7410f821e3f2c5f6410f82322c5c0848b690e9e21ac43680911f761f3c3ec87db1e6611fc2908cbb088601845ea810f17be4b3c0b8846e821f04640878b168213042408c8b172212223a084c119162e04245b48beb0bce44245dd410982120d54090801717d904860848ab50232048458b4125948a4e5a090c31d0cf22134354874f000609d49ad8a3d0c2617c47d7819d1982116c12541099f961d3c08c8b1717da18ec048866902121f443e783270f223ccc678812d02421abc5ef8beb0e9e33040308bd5148a14442ed92ce8243046458b831d0cf21bac6604119823204843a7812516d20cb40e28d190fda24c409f8ab50276373209fc6a90e9e3cbc9b08bdf26be01ea09dc74f024a2da40e287ed02424e7c7a841259132048617d874f17da12ac31d80910cd2328c7a687db033a02fc0e981c5018214b45b489310f4e17dc6f240358ef600d43094119800628f2087c10f0cf24cf2087c31d1b990426048874f08e214bc0848b69021e2f7c3a790df02ce428c660410f8e9e18ec0b8875e82131ac413b833f1836054467c410785be4bea080c2371fc903f635893d6819303f453680150d6203249eb8a671436152a07fc01501921ea446f4015824e36f400a8a6911d6032200ac0150192001c53680ff14ce174c13a8a3b24824bc207fc00714da032407ac1bb1649005607e8a6d002e169c07e80f514da29f43e78f330fae10b45378a290192049c2f985b5217e179c00a8f35039a292402d832700c2325c3308a1081fb03f435480dd1476294c2778d1311bd03f64f09399208503d66bf8567019346844c1405b8c32016c06489e11699032602d80f505de06ec06440f5a25e016a072c63d059d03264d085e9169502f629680c880b7016c5a68b15017a242c27790a9166102f602d8d131699016e30c8b1509f213b44858b312676126c35280bd0f4e12c4062805a817b0394547861926761a940ce849b0cfa02f4873818d01ea0a2c3f18a18817b039430c933b0d4a2c545a485d5017a06bc07e40bd8936008c4e680c501ce02f431483dd24e102f6011867d017a18dc0ae8f6b09c503f6547849b01ea26e499d86a5033a1f144cb80cd0b1245a450c9033169d03d614b80cd137e12d2072c61926761a940ce849b0122198407692d103c2039433e916b19a63d848f18a1904f61e3414d89970a3a0f643ed93771691039607292c9048a05b41478189168a3512078c27723e1037e0e3854702a2055468a928c81b7001c1ea40d79d763adc1f58dfa8187110c4d540af8bca243a04ac06108810146028802d91d202bc46c80d7005a025447392dd11c201f48a2409591b2278404a40af815e239c96e88e100fa0eec663800711c629f43e78f33018623a494e868d024d02be474939901b602bc46f40db80fa4b7447040d78886035c46f807d1559035e47480af815e4522061c05111d202be01688d7015e42a447340b98a520e7a057d2dd09e6238403e88de805b42a401692dd11c20ec48c688d8812b17ac470402d805a239a03ec07d093a0254291854904ad02567a3809508750286154897680fb028403e847a81570b8c4d340a9a00e1682052ce91124e3a9a050c07d000643d405090b10eae4c0c86182610432153c3018d2d198e46bc107819d03ca07cc0f883a702ba058c0b091d11532005c5558bb323d225ec49288e711562442050c54f0d5e43d404a91c7043202840018529242a48640ae816315362aea050c54d012a14bc44c827924de1f340dd85f102c6259c84680071b4e264a04fcfbb24161f4204ac57d00fb055c7de8753141202540aa807c812b484c2b7407d80fa05f404a80030141025603e80950ea605f404f407d82f601f40dd89b500fa1abc34287651f160544114863505923582050d0f508a208641928151218d027e00b845121190256357821d1a223e4c7bb8d471fc901f6357884b02f201f2047c5890b4501f6047807d06ce000c17c82750b4243d410c862b012a15bc0a880a10649025603e808f06ce000c17c8d2d0d5e182c16d860280fb01f404a808f1a5a1abc24686070ad61a942d085a50c6618942c58f43057605540a9815126462a7411481e3001901f6357860b1a5a1abc03e809f0d2e15ca04fcd2d0c06168431286af13a9025613c808f8d5e183469686030a9e055441d8d6280fb15a47de406180fa149c341906b00c201f4341809f14b61aa43588437012a3fe400e8db1011e442a04fc0211ef9026e2d48a04812b01f43418ff9086e36c40b19142811f0a3412d407da1ca026c03e80610cee149c67d8095007236c47c58d29013e023c050c34b218d026e8728061012a01f433b852719f600e446a9109093a432c17683010aaa063c0238cd10ca6096a04ac527012a415c52d409580c201f40d782190e2e01f40e0913f14b604ec04d407d80c2149c03e85a1243a18cc312858b04320bd409d809b20ad01f603e8527012a028409c909f20c9028629381630272) (ReplayFast.packedGroup 6 0x27cc2dc8fac832f126c258867d01e609a452b418f8e1205f63408c2c821b103c938402180361de433084a701e6057426f401b821a006c00183af261634bc01090c3131e2a2a086c661052203cc253810d09be058c912410d821a006c0798661094e137c0be83af03a6063c7e580f6831f0b7c07982910771043600d80f30cc249c4207817d076a043416f9310821b05fc0eb866101e6129c134866281ef03dc39b401b82fa03cc1488023003600843308003095e06f446381df19890416082810c82fb0b8c14880f30faa008c00d80210cc2058c0de403f8b3600fc0f790d1007e07bc3b6403f807e07b43428197097100fe0f681ef000600fc0be818f152a1ac41ba867f03822a9c256821503c648343bd418f807e000c1e881ed031e1a142588197842a1afa0c7c1ef089905f601f80031f0504366f0810d1cd505de6ce8ddd07b9052669891bd11e5050e0f292a082531794622411798822a1462d40e982aa2752066c0cd064205fc0748d61093e12849de40e981d20334120832102fe045c24786830cfe1a14919804b01a207040dd8a312541045e34186850cfe48cc066804b03820c84074824102fe430c34186850cfe48cc6ee84411eb606ec87c40e9819a0c840bf8cc90d0608f430940cd864205fc0a880cd0a92357a066c0e9019a1a0c33f86852466070400e831d043e4bf2074c0cd063a0c840bf80e9091e01f43d182750d822832074c32102fe1a0c30740cd864205fc06686830cfe0c840ab817f0d0a48cc4fa844101d20c4c97440e986421c2c0bf40cda6721c6c5414011819a0044178806300220334074831910bd03a607284ed00c60044066909302fa05840b18177025201ac0f9869d0336081a072c0e50a96018c0668011000e0bc4849816302c205f48f4817703e607b40cd8e73159d0396066801100c605f417080e9139e0d1434e40cd80c601f40728117002e14a40668c3f1716312c2f585ed021e30044ef87cf0ea617d4799852f1a362cda066c01100c601f40728117002e14a42f285e9170e276c62180cd0bea043c52a8a2d1665045e00184ed022e018c0a1807d0291050e008806305b2359a08bc4ed0c7e018c0038669031e17940a185e70bca1f443c88529067601f4357811713a62de48298c1f0eca14bc516824f0a19063e031819716da0cec1388b7d031e41ea0cbc12700c614a416b882d00fa37342fa8a2d1635039600b82db00c501ee0ce818c80c7000c008800700f602fc0728063024e08bc274863f032e3f540ce827f0336074c02d8c6913d610c4843422f802203141179155187d08be00885eb166a3002031c5e5045e039403d80bf0006001c2f3823509d218fc06490751faa27ac031827f012a016a11ac18717f908be0728a2f0021065e274863f059e0322072c07b017e000c003895f0bbe17940d6819b033a0a7c28e87db1f761ee40cb819b230e06740728742832f065c0a4407b846a01ec83a9335045d08d603d819b046e06ec88c407b89e613a403d933309d213cc03d9335046908de99a8b77045f257c2f2822e846b08d42749074846b2fbc88f41ad8212065e279822e819b03341759245002d004600382370022065c5b8800304d6066c0ce8f0b228a4ccc05f8e2e832f01f411b8611032d00460088237046a09ac78583b50cca17a46cd81ac846b08dc11a823700220a0403e87c30bce13c45fe42378bca0046008831f032f0b5c0cb84f100f508d603e8516845f43fc084422584c6016a067c9f5019d084e00180c8841f1aa46c04209a1b6016a0f2c02117f104ee5fc857a815f04ec057890d121e03d42f488ba838f1d5c2478f77235e07dc859418180060be209dc0af121a06044898911121e04ec03e805a83030604057890c8367024433441818ace22ec2f4890e827706042f281c70bd21d147e880070006014409d8fbb0fb614840d9890d21b64ea40ce891f252640941028fa112b506ce2f28003000e071c7e885e90302048409dc051119222ec86d8f4d033a02fc09d4181800606cc2f285e9030223240e4c0610a5a27d45bb83bb019d06060d980610bca001c18e818112b614cc7dd8da70fa644242ed8017051a1e4a0c0c31d036609d40dd8d9b214a34b412583ab032e0f741898180836719e42f385e5038e3f4400388c103a625040ce81b3000601447dd92f505361f3c478827b1e6629ec45689430be642fc967852f21ca24f20e3c63b000e3c7a0e0c923097100d60cb81c1038e1aac69788c3043a232c1f085d3078e36dc77e884d1f960bcc01a8d1111a100d645e88b9118619241978035091a2d520e3c52b16a90706294859303820a644fe86271f21070613a9166832f24d40cb81b101ea3dd20d8c5e50211066e0ca86a4832f000c0288937036224e40cb89150d62066a0d8c1490d464f5c7ba419b8bce24a42f485e5117e0424190813f0dd5065e0038fbb0bce24a43ed85210fb211fc3e78f330ff61fe41aa8a2d120a018449685e5021201f4497888908de4b3a06bc3e901ad025604a843a831f0ed453f418d9a5a0bba0c4c2e30f7d06160358a1483030f94472417b894a26da0bcc685240105d6060911a828701f4084413f8cf64f5a092c109024a0eec09f41258212049409fd1c7125504960848119024a0a3409f85870b12169490e80951b36050c0f881e521c6493c23281590d0a)) (q (ReplayFast.packedGroup 6 0x16ec034808d02a6375405b8a6080d3057c0aa8d0c806709e4358860d0066354c8958602806709e407c808306aa09e47ab936f043602148cb92cb006601a407c80970692434404986bf0826070204bc1e904f21ac430984110c06026a042c0f9161a03e413c8083807e07ea019c3d5000e3bac7278ee7196a093404c89a313f61ca4393820d213a1b6c070800903d23b14061803280ff014413180ae80db0894064404f80fa4ee4294802327364004022801b027a4cf42fa8a4e809b06040bf8ea701ee152c2ff40459a22009a021c13d0d0d009e00d80270086005a013c0270cb2126c0758d7c804f009c021c00d0cea04f435386eb192603c2013c0270d463fea013cc9301ee05fc00d81810006126c9418e7d004e010c72e9163190a10f402680c1009d010e00e813d009601146428d08804f19640018675004e18cc9588c93003606040bf80431525013e5078a1e808704f40218082804f126c80d92831926006c32c80030cea003409e9187004e010e2968d20804f03dc0bf8181027a10f475087c1238e0b349ae813b15261c340f2400d9b92009c9ac800c804f49b4006d0a9003600341da86e7004d003600187c50936007c021804b01a202cc6ee804f00361c2434080dd03024ee413a82c91b92366c03686c5259a3c9c72d818102fe3cfc8e284e30cb205e41a9800d0a9617fc4c58e9a80db1c243408d80809f1c2413a87c500861a046e4902d0d8a4b349ac8100809b06040bf8017014203dc750404384ea1b9c3e2813d2225007e00f87090dce1f14878843d018a1a0424d927d21c2010c35e8a6b277a3dec1e9839709c1010e00f87090d0232646cd86e70047006c013401f8dce010c01183b50936438400f813d1392074c32984d480870e9496d8023074a126c87086e7027a12bc124804d0ec2087a013c01709a9008e00f83a5093643840118f61004e426c073810d25c5008e01180e7018a487c0ae84e302a2103c0914023874a4ef2010c027227e0c5200fc01b0cea19e437386770cfa1c24672803706a6126c84086030e1d006e24d866100fe04fc00f80210036008c02780430c5606dc7eb4043803e01fc09f80210036008c330849b1ec2137413480f303a1008e38487c50cfa012c669806d0936063c134401b8036008400f813f02fa01fc330849b0046010c669808509ba4ee4001935d13ea12dc13a86f28087000c47f817f008607d40eb8029012203da021cb0d025d008e00d8255004619ec4508155020d008e010801f027e01fc330849b19a613749ae80228053365c0fa81308047007c09e849b096e109434080288037007c0dc807f0046010c04b801b0b19025e03f802319a6198404b81df01e60b540ad82a2812f008c03f91748087126c03f8023115e04fc1e18021003e010c572899503e2065a021c49b00fe008c457813f07861f12014c2df04e6420c1b64023803e126c33e90c9008600a40118097025e079c02185cb0051025e0f48b06805318ac33091f502c600a4272404387b247d40b1849b003e19f4864862b00fe19847eb81ab0379008603f92d12592008402183d903264b4424d85c322b5010e968816d07ba19f467a401f803e025c0218021804206241854097812e007c076807f0cc204f424d87c50962032c33e824902f62cfc84d4043812e007c96880ed027e01fc24d86c125420e1484d802707ba2b74021913102aa048a04bc01f01da126c373858d0dbe0ef411a401f803e008424d8097096209b40db4097803e008409f807f0cfa334c6e4806d80064d72010c6e7027e01fc330813d09361e9c0f187c5229e19f41db802122ea04ea026c7c5076e009a00fc01f027a025a00fc01f027a126c330806d009a1bbc09f807f19a6164459f907e80db013424d801f22c604f4117401f809a1eb409f817d093601b425b867d01de124400f40ef84820422036c13f00fe04f4360806d0cf203bc11e406d8cc20b34669401f827e01fc330813d0936334c166801f0e1a04ea00fc07f19a604fc330813d09362934036801f02750136103823900fe08dc669813d027e013411f424183a63352026c04d00fe08dc66982390b1e34aa11fc0970b2108e603f8237009a19840bd4237809a08d424d867d096108d603f866109361384665838507ba006c0c9c16323e9006e24d801b0af101360c9804d036d08be33c823c832704fc0be90f1031e08e4296845e831f03cc572413f827e06ec0c780f30f1a16920c7c07f027e334c85281e082fb01fc330849b02fa063c076936105ce0b4433d81930489063e0be87a7093609b40c781b78006006c068413b8b22021400e89c880ff18cc11a8da100fe08d40c7407f846a08bc147828d027a08dc03f80ed0b1a0b8c940813b12a606dc0f98246847b09d4036901080ff08dc1428291051e0a3406882c900fe08e60e984d4846f1f1411ac235051e0a4411b80270752020a11bc28f051a04f46848275185d08d6147828d027a03ba117c28d051e08bc11a807f827a126c03f91630096342211ac01f027a03bc4cb87c50592254a117c62f027a08bc43b823527ca05fa11ac62f027a08bc375828d05be355c1b192fa845f0a44142822f0f5a15b496480d0845f1ac4340828f048a05fa0dbc1f5036d081e022813d1ed90796675897883c70e943e2419781e60a4424d866124e212c433e8cd3032e) (q (ReplayFast.packedGroup 6 0x3f7c87a8085043239241fe8ee8810b001c010405f8042152c021805e8107008402087e1002101260108043021e02440208049115218fc3f0887e80bf20e43208007009319a40104043808201243e887450006008402f80430a95017e02f88a3221201a62f3887480871d142f291010085017e6bb882a8093012435893d70042016402f80691f161a92034c6b119b2008402c805f000e01d40378e5508ba36ba02fc021000e01d40398ee880b33d1c04a40498fa21e4403880750092017c358807d00b601641908fa510a61ddc926884680bf000c3e887451aea15c4038806f00e6052c1828167064e49a440385e90085016640685e9109d01263a28fd100e201cc00180491aea069c40f40498006008403a8073104220cc848819d0b4a3f7c00386a51b72114c7744043824e35d4427404190c601042f4880e8083020c001882300e601c40218dbb108214b402080210bea006c42d84e910ad010e0ce804310ba17944314043832a020a020c01700430084020805f0fee000c411806900861bfc7cb8ca51f9620d2021c0210082017c3fb8003104601bc06080710299008601080490086000c403404380920084034804100de0a64042881102e2010c3f7817f0182053c40482e500e201bc71e8e7d00b23972021c02100920214408872508ea1d740b8806905ee010c4048cbd0d322072042c049004201a404293810fdd0216024802100d201c403781690182051c37f8f97194a3f2c404405f9a2601a2024c0691a2601242f4880080930124001806902d2017c06487251f9611d440f875d197a3444418405f82d20124034807100de03040a386ff08ea3e5c3ae8ca5053e017c118915680bf3f2c41b404980d201242f6938101410126024806900e201bc0b480c10bda051c37f8f97194a3f2c03e88388093000c034938100a234bc41381c709de2092021cfcb00d1008604c80690042012444f86ab00be225404d807100ea01bc2948043110e12542898cdb0f32059c28d814d017e03ba024c02100be01a4020807100ea012442d888b010a1bfc37d85cf1f3e145428885131ae621f429786170c3e194c00d84df106e034c3d9408580420124038806f029a02fc04288970bca226a042c0bd10e6179c44d404980d21aac02f807100ea01bc02487bd0f76146c23c809300fa0214288852f0bca052c2f38cc310e9021602f8096809301a4355805f00920214049c07100ea224428a85111442220a042c07500e636cc8d7862c809301a403a80730f32147c03e809301360104038807310c6228c3f2884f063a17ac79b88788043010402f806900e201d40378003010a225443388310e4a05c437f86fb08ea336c7cb8f9f01861d7424984950a220c74443852f0ca6006c77d84df107e05640a78fab21220d7c40280bf033a09843e280e704960e140248020810b017c034807100ea021439286fb1f3e1ddc44885e501ea2232042c0e10082218c034809b0082179c9a0885480bf01a435480850132017c429831d24990266688806880bf021417d80690136017c076889f102e02fc04c883112de0d42076c00301be032486e809880bf03b4038806f00e61c9493386fb211235d41828327010a01a402f80031061017e00186a100be207c4138f2d09d60142076c04100e201bc00180ec81c31a0c191831d027a03c4034804100e201cc39286fb1e6642243f288450506444427580e11e5a1fd2078c069008201c4411884110ae35d43a5851f08ea1fb40ba8283233a1fdc79680e081db208c6ba874b08ea43740a6401580060052042c22100d201040388073010a03b44278863065a1f943a584750e4a226c03e852318561d3445181271a32344c01a40ed810a01a4020807100e603b407886a901e62104411830525820b7407040f380e201cc3f288210bce4cdc42140f181da02146ba80f10bca2122078c069010a03b46ba8041108201d4039807d00b61c9438084750bce10cc3ae88431b66433431683bf106503b6034807500e61d2421980939b6608743164085863a01a404d85251099020e43185e710a901a602088650126227439286fb1f3e01a444980ed010501a602088650126227439286fb2112021403440ef8a52435454183131e7615dc0ae871481db01c403a90ef0eee221402288b481c320d41968832818701c403990890186216444a87e5108d030e8448f9f00e201d403987770a261dbc42940a180fa1ff2020c8990081026e6bc8d0a80830104049c0930bca22c2049c07d114d02166ba80928083021444c809b1006224c038807500de0bac41780a1116a01040a58cdb0df612547cf9089110a14446ba86590a5e44e442840418082021444c889300e201d40b386c31132028445a809b10060bac41787990a3e35d41a188508143021402088990136200c175882f112601c403a87770f32147c6ba88511162179c884887a8137000c02080851132224c417806f013622d40a782bd107a1e24428409b80e201d43bb87990a3605d204cc76b1ae9025e2f2888c810b22640424093800620ba042d0250107206c2f488b080d32144030887b0bce22c2020c899113900fe2f58b72806700cc18c834121a100ce0198279068e01a49b786b101f2184c10a8cc7007e07ec8dd80410822072c430915c807f01a407c803e80d300cc13c80f90406080409787cd0b7e) (ReplayFast.packedGroup 6 0x19a449587d11fa205342f48127029f49cc97a414d92fa42447d5819d017e4dec186414b828e30840844147827e152c0348dc6827f290c6108302827b0324370805a827704dc03841318156005a067d38b044e14b418683bb019d04be0068010825340343d686108247001c0e9819d25ea17e4575410f8fd605ba086c10d0d52212c0f88672821b1aa4306821d1a22180a080c6a31b3218cc3128101020f0d3c15b4101863a4802071c209019102a605480e317fd02a60948c3d04ce02a44ee40e38bce3112054c5e918890296786855f1d6500f635193d7002500ae0ae82288027004c05493270aae057c57940138152038c00987310112040401e807d145e05fc89786a324320f8c3c08013076a000c90a9155037e454c02f8ccd03d21f2c015801707aa03dc26680a481c7038c39886a300fa47c2071c0a90d464864071912f076a004c1f1916f01d31a8c3038cb90589038e07186a30e6201f405484910c16180433a892b01d2486484d858b0b3e2c7c2d040e9a47600ea071c0e901c61cc405480870d4606fc54940e98d4602a407440e38d4602a40fb80e924321cc48c383dd00fa12440718a4d1255038e1e081f10202041c09185a101c61d42083c07d0869040668780a98c9e00f432d80170c4a445c846408d8b4201f40f991f080c701f45cc403d807a0ed403e83bb173100f687883491e9600f43ca8b76807b418c351807d13aa1f347ef8607092202a404685a50b3e3f1402f803c8087004403186af0f1e010c031800300fa006c9dc821703a5010e0218063091e457c8c786af0a520612021c04300c601f40d9863d01223eec63b406380c602447dd8a5d0036040499d810709e627c42f78c16820f297408081b30c7a02447dd810d18de13dc083410d81222974080933b00363eec2eb9198820f25d45178bf28203006c04881b30c7a3eec08084f3020e1e7449941078a7e0422080c90318d9008632e8cab07ae45744c740198042006207ac02106d503ce010833081e300846a540ef8042109a076c0210da10386010904881873204635863916a502f62f48ada817302e40b58169172102e648d817112b102de3448d11010901260428049016e34447b940b7816e34445ed40b7816e02e4312864f0ed2423205cc0b71f8a42f205bc8d313120482024c04901574d6400840a986921a9c34283710f0218944ea40a1a306278c2f48c5881370d3432d880b0421025e33487d11fa20a7c0e180070cd21f447e890db1682179c591409383760632042c07b18ca025c5ee89e118ba4e64049407b810a026c4f4807b0bda317203dc09717ba01ec0608a2f12c101ee03d800725ea2b7c04b8bdd053e14743ed86690c7a45842eb8c5e80f7025c03d8bdc8137025c5ee90c3012e2f740068c3109d2315a04cc1bb148d025e04b896109f213d42778c6518ae34bc6184097812e319417b917b1eee30c42738c56812f025c62e84f309da315c618819b1c3e06bc391409787ca164c04b896109f213d42778c6518ae30c48d78653277202e46ce83a907b9025e04b80990ffe319204cc4f309da315c618818914ed025e689854b18c9024e2f58c0e810b000c5324083a04610ea03ac07d09a901ce4bb807d138101c64bb89c1119e0c5c133894680bf06ec02f82f10155017e0fa82a51bba0b24381804b00fa00dc5538f2b0b3e248c340868500be161c3128ccd09be055c4e881e705aa451c0c0405f8b0e34ac21a403780fa0a94553804b1e561c0c6ee83bb0b3a017c3118677087e2a7c9a3803680bf0a94257859d00fa012c06880b700be0ed421a405f876a0eec32e89f303020d947dc40418c6a09ec14e80bf0dde458c89f402180be179402f85ed10320084020835500df005c034c01b0021017e010804106aa005c034805f1166043c3e88571114601f4392889a80d3017c010804106aa005c03487b70fa6043c0d988a90c7a0044316933b00dd01a6010804106aa005c02f80830c5a01c4034806f804201041aa80170cbe001c03a806f00e634b40498679051a02144f68ee91caa08ec7c540938042001c03a80732032416477440858cee161c0548cc71a5a00840208355002e197c003807500e60a341c484a90876062c7744071804201041aa801700be020c316807100ea01cc042857f0c2a186c30e81b30fa23f443a28791012634b404d819d01521c5c28991d3060e0a6c04b8061036a208204bc0031051024e020807100ea01cc45491db109201844468515220e21fa042c02100820d5400b805f010618b403a80730bc617a42f880851152205404987d1021d024e04d804100e201d403987450f221f94424831d00c222343bb933d112d0216010804106aa171a041c021008201d4039863d1b6606cc45487d100fa15c4392889e80bf008402083550093005c021ca5d0021010601080430092001c02080831e9e20e2020c021008601042a585e5021e22cc671805e81070084021810f0122012402088a919c6020a024c021000e01047ef86b127ae02140378073009202247c58e488093010487a86b127ae012403a80730e2e110410c8ee8810b008403a806f000e1a942d2845321723952041c6690c7a18b202fd0550c590126010804300be043c00180831062010403880732202214c6dd819d24de01240d190251039017e020805f0d6201d4037807327ae)))) (q (q (ReplayFast.packedGroup 6 0x37c29580a0816f31ac05b8527030e03ec2739275188102de05b852d19221d5205bc035014e31ac00180b9017e14b40c387a701f6139c62040a78eaa3dbc9ac852918fa4134620807798d6139c0c380fa808b011403084d4808b0d546408b530b820114620807718d6031c0b240778c8a000c53a81c50fda1a4429780a70cae04b403b40a794ea07143f6868f04fe124c19c85d918f90116022918a80ef48c4653404599020d545a985c1019e0d540118ca722e604b44f780c680831ac4343402386aa02fc0118c6b009e358440b85291882189c01a85f516a6045c0998a330a5e1ccc3cc851f27560b6c5764023817e0d54452817100821cbc39a8fd11f3e11fc3ac835d06be094440b8035004631042988f2509ce159423480a7088e03b2011cd270045010605f881702e200d40208b530266436c879819d1902011462092530a6212543cc8cdd0a42147c03b835f27621cb2020c4d5018225c402080b6826344b44848f1c82531abc3c784d4824b09fc060829d0e6a11d463582bd02d605d401a812d0a4e04946b28c810eaa45cc8128ba8824b31ac2758c408247329c131812d0e5e1b2c15a40e79752442426a40e586aa141c07286ad16a5039634482fb009e045a067c00314e901ee03d80fa819b293420b80fa819717ac4a7403f9c6e043438f8e37171a00fc03180430fa23f440018a2501962464523819d03860a7a01fc187019a00fc5c340cd971a032c5178918819703e4065835701f5032e0c381d3002e067402187d11fa2000c8928a24817b329c02d40b9818e29d48628b52812f039c26c8fc2810b149c01a4063802e0144398806300a3005c04280510a9603ec27c812911f202fc0038d36810b025c2a5808500a203ec27984ed102e02fc00380e52736280a04bc0850bee0214296805101f6025c3d380bf006a152c055910909e6016c63692790266329a04bc54b0359021612a808500a2152c07d81d3033a085c04b84ed017202f49dc8ace817b424428e87db000e3eea05cc255010a074c01c854b01563a946214097810a03ec2798390810b152c04287a92019021600386b3064201440428f39012e48c469b409780a20c840428705006a14ac6678d790d664e142a58007152204cc68e40858a96048a028c2550a9645fc07d825504f20c8427c84f300a21e6c064407b91fa0fcc2058e0c80e709f419786c680b313d407d404984564b0201ac07b029e01249c0807b00b201240398035021a256a01ac5ed00b2000c028807b009201cc46290c3006901ee001804900f6152c02180910fa202140e9819d234a3f443d585cd053602fc30e8399150502163d1804880f701240018085009201f40248529012e0284024813f00861f6c05e8b93167a071416d807a816f2d1c5fc40a18bea1c6204bc13f00861f447e8804903a6067486d86fd0bea04c2042c07d14bd016602c80fb05ae012202cc05909f2025c62d8667016e016405e84f9172e05a405080c1009214a407c85f5168645cc042922d019a1e1a05bc05909f242f2050c059000613e4531409780fa012202cc0590092025c05087ad016d028604b804900b20f9400180f9235e028405bd1c11f8a193c0428f2109de2b2a050c65302ed025e02480bd1a5e13bc5c14059800601642778a5080b334bc024c0030092025c05080c9016e021402c8a07143a42a452840a180923f2c02480b70142012405c8ad511ea13ac8548aca8173028405e80b9010a025c0248f2119fe42a48eb40a19a26012204bc049017a025c689891a812f02f40248b9109d642a45c140599f96012605e8049172e02f40018a27002e2e5400385e70bd217945ba89af1726006c065937b06de0b040ce8096809302f400180490192315400b804300b20214516805b18a6000c2f38c070196462202cc03d212d012602c8049029901667b980498092000c05081471842016406580cf2265032e610805903920eec5bb80cb05d9033e2c980030bd204941dd8b7705da012c0674147968217a4090899e8143028405e806e8093000c0248a6302e2001c9ee81468093052c0ce90db1fa21d640aa93a9009231842f285e70bd213d462d8c0d13ce12240384155a1b614743ed80bd0086005a0a5c14b029f3dcc0a6cc610bd230844f3414b833604fc0218a2d028f13cc024413f817a04242a58ad6817b166c05e413180fa2cf205ec0bd026204fc2a58ad7000e02ac04292f51f76052c0ce87d103a64a4c3a29109040a051a0a5c9e30156021497a8fbb0fa21bf411587452212051e9608b3c827f02f444c8c5b11320dda05ec0bd113203f485e40bd815604c407e8007029e02f44c8413180062264531854b14be03f48d08980824b179c4e58c21181104669a693a3183d0426159801681c3000c50540a38146038206dc5ad01b503ee07d821d023103ee098810901f617945f840fb827e03ec105811881f7046408681091552051c092813f023204349ad81090be2179455b887101f62db2092c12517ee04c40d841479f96046209fc119021a373207dc32f04fa190c2c08b2f1f5e1f9c3f487ed034a067c2cb8fd10f8e173c2ee85210b663eac05691fb06ba0dfc07d84cb003103c626480f08263043408c41259a2204660a58147021204641598003002604c42f4812512f904c60928126823304fc08480070262005c12a81190c82) (q (ReplayFast.packedGroup 6 0x9620c841d0d810076031801d00be0204030850f069e0092031c6a3020d0096012801d02ba450a01dc03b01f5017e02f831d069e018c30380e9058e18a490040638cea1a8c18e86eb069e308430680631b06021a031c6931f8a021a02fcd11002501460808d110051013e7728ee30a163a22022c0cb1275007e08689d2801f3444007801f0027004c00a401f8242007a021c0bd019100e66888038807b19340ea403980fa00a600f800e8047003c610801f8bca001a007c023184200f4031818701f614b4011800f0bea011403a80510036139c021400f813200d40078029003e017c01c832d00462a1c021804f0036022204cc00f0052007c02f80390006049c0e287ed01321234357881721aa02fc9ce40998046007c02f800f0052011403a935f00a2006c021408980ea014201ec5eb000d008e00f805f007a008c02281710042000c0938131017e2ddc00a4075808a007c02f800f00524e5c03a8089001e00a400f805f272e14bc0308b3b007204b40cc402380fa0052003c007004501c600380708127001c07b4091800e0f52044c0071331021e00384d480f7001c4fc4075800e372a037c00709f501a6003850080cb001c27f4063800e309202fc007175d01460038af4808b001c6384043800e312201ec00713fd00e60038b5a8053001c644401f800e00a401a803d18e2003c0138255024e00e45ad8c890c72007c57a82e100361cac6248327150d00f6003802704aa049c01c8b5b005200d401e80c1027500f609990c5138e329a01cc007004e442407e84d48053001c33b802706421ac407e86870a4e1352013c0070eaa1cc4010c0072119007e00382bd00e1005e2e980fa802b001c3aa400f807a001c01190a7000e003c63880071b1a01d2007c027000e312427380fb030e1352003c01503a60654003800f002a074c05c818700a215f45fc81890359003e00a81d30172001c17181870a5a008400783a9077a005c7b48115028612cc31389ba802f00540e980b9000e0b8c2968021030e018c00783bd0102275c03d400f802a074c05c82e3030e003c00b83e103be07fa00bc01503a602e417181871a7a03ea007c01503a6061c296806320ce01944eb801e800f001c028801503a6061c8064007802a074c2968063091a118c00a81d3000627d40038063001e00a499e4015802a017c048800300c601f401c8529000e005c3d2848d08c600a604a8324802f0054001806300fa00e400b8ea501f613b4061401785ae0056031800700a2005c084804500861f447e88571002e02440038051033a018c0018029017e08cc47b829f05c6062c5158985002a3b9c1168f1c8053005c0148187002e014469381ac8053018c4e9401780de4cc400b80430fa23f44048819d0cca0ed42ce8069053609ec043802919a610d2043c017033a010c3e88fd100d2024417180630e620224727806f053e48640d792151e56364c0c1814502a23a9a034c73100d101be398801700861f447e8819d017e0a7c034c0630f41005e003801680c7001c037401f93d6061c07d80b90a5a000c3a084b90382189c25082e31376044469e4011893a00d2003c011000e02ac88087cd2096018a008c007220201a400f801080d3001c8808063025e001c88481d3000608cc0348003000e44240e9803906322a5c4de4069800e440403183b70f8a004202fc2d700c5001e2cd80ab0172018c034809300220634867819d000e000c33284610f924cbc04380bf00be43048aa809f1c9e02cc15089d105f9024e03480b913a501a604c80ab012602e400181d3033a01a204cc32104e6000c02182df0fa21d14063813701be067404c824303f2081481487df064e1b84067813c8133031c09b80f90132006c001805114aa13a407f40df818e04dc04c80430fa23f4400d800300a2038c06790db1b81033e04c801b00a228e2063c0990036000c0ed409985be429404c81bb207a40a424b40938126018a061c051051102e60c3806280d3001c02890530232328c195405180a201a42a5405180a2152c2f285ed00060b7c01982791c4a2332053c257006901de6af803480a3000c02885eb014e061c27980fa80a301442c9854b00861f6c03b8003064a02e49c689870bca17b42c98b65140207144d240b9800617ac053c54b03a6067402187d11fa201442f6899d12fd01de2f6859305fd01462c989d3030e03ec03087190b2617b427982fe80830acc4d48b8080434f9400fc051003e061c0e9854b00820a6401080451ec60422022c051030e1a7a020c54b01c201440c3801f0a9604241758948804704a403b8b53019e01145d48c6b004601c402082bd204a00d2020c0cf004601c403b8b53024a1e2a011c755008200d40118077014e030c57640a7808a2ea41908023014e01042ac8c6b1902310429a82e11b2a1ac43758372808301145d490250f1601145d486770081029e0538aed004601dc061803509462d4c64083330c8e033c2928817017e048a053c04517520b849b787548083149c3aa8321008101de07380458eaa008c64080a71882011401a8c7d0bce30740728076816f139c07d40a7804601141aa8c81014e2bc40638cff00362bb2053c023008a00d464080e500e9028637b8ca0804731f482680b701422d4c06f803518fa029c5d4800314ea17a44fb878702ce008c86240a1816e) (ReplayFast.packedGroup 6 0x190c0888f8f23f616bc06980a30a5e015c3ac87c70926137a08ac27d0bf617f42f88114814733fc0518d02822b009c197807501ae232440981111941044e01380d713b500b62f8802d1e4200fa088c5cf0eb6015e1ae80a306b500362c0827d065e190c00682bf0e7e173c216875b0b6e0d6c02b80a2805b009c0438689007e01d400180d7005a253c46181a30c1a098436c40fd80e22c2207dc0d9003e038625980bb8c4e02ea06cc3a5000e02241f180fd01f6104c070408581b20212087c113010904360f78084821304740424107823e0212080c1f7010903fe0f5808481fb046c04240fb810a018c0c383a501b6046c658848f00d1018e013800701123da4031801c81c301a4040c1571f79018e0708f69095a114c033815702a2020403140e1810a000c256811b003e27f2040c0810132038207bc0670835039e01f816901cd038678b8f1b0a163a52055c01f09650186070806101563852070ce1901323c12020c04101c22b22076c53900b101ae00f800707c61aec24f84b0803701ac00d404180d60102075c06b085503a6035840280473d7401140e780d62792072c06b0651038e035830e81c301ac4d440df80d617fa06ecc8d0045036e4f0802281af4d6c01140d180d6262a067c06b0da9032e0359296818f35bc01140c59502008a05ec311004502ee7e28022817319ac01140b58caa008a059c6530045029e3288022813701ac5d3403f80d600fa04bc06b16f9024e0358352812301ac48b408f80d6247a046c06b1365022610e802280d301ac0bf405d80ba2afc03440878d52008a042c2d3004501f60118033002212c41d28f5c80b3001c02c80759a26008a02fc01f000e46f41ef405980b2255c05b896a80b3017c02c8c3a804b009401140719f96008a035c899004500ae01591d512d500ae29c802a80c7021401a404b8096018c03a8e148097384c04c8f02806f007c94580bb096500ae299894c803f00ac296801f004500ae01186810cd63444328860326b500a61078022804f04340114025821a3f3c4fe40238046009a010c0110121005618d82870555003613e86470fe1001e00390a90051001e01087c5078200843d887ad001a42a400a87a70d02001c015859d011a009432e803702ae47ba01bc00d004248643d3802b0cfa126c26f809709b5009600680210f5a1e9c3d8868109220092015c5a101d60782003cb990302001a010c00d2152005424d802100960224038807d096200dc015800782fe024c753800700d6021a044c0210e120eb40628d930097012c0068944810f06040bf80931d45012e05990710e12008600684af0042168c04786250b16161c84d8d1f02ed008601080b3095e012c9c94021801a0784257859e801b42a40c3800d0041006e5d18fbf154500567e580152676006c01040159f8e006c00a40819c5a26b46f4407b80f63ae475f80811bf101ee03d809b017237ea03dcdf501123aea033c007043a019a003c08700f6001c03388eb0041024601980a6810f0eec014406780ce02441da8187010d02460338091077630840104067817a031c3548d6f00ce226406580b5019e034450e889901a2226424585eb09d6344c48b40d18d5203445ce80031a26032448e827d0b0200241598ca50bda1cbc4d8873911de328401987650651034624580031a260324511827d065e3a3465080330e761c1c25940cf8196019c2458009017a16f468980b50196019c24584eb00120e2a05ac0cb00ce0edc24586a91ade037400480c7017a02a405a85eb180902d635480dd113200fc05a80031a260324790894c816b1aa406e8899007e0cbc23e80031a264a6408780330966034405a8afb00ed032e44c86a901ba031c05e810d0006344c06580cf019213ac52a40cf8012033c01f8f211885033e00480db09d631b2065c009129e25cc48f8a1d12c5019e35480dd021a002406382b3017a000c68982150196033c06b80df129e25cc033802d123e258c13e8535044645e468181cd19f9037e06f91490191037e325800904fa017c01f8c3318860cbc0b987f10b561a6a06dc4eb1e422e6a06bc0a918f6319c538896d174a14d413e80d525c9033e00b80a90012033c4ba84eb18dd033e05b8b9d01923c844b240c79f96031a065c2f31aa5031e05e80c71a26032c35480dd021a033c56784eb11f1033e05e80c71a26032c35480dd002e122c2f58abd09d623c2065c10d15c2005c2459140818f02f47e58ae30d5203740548d1309d623ea061c0bf0183004401984b2817b123c05e9381017a1aac6b780030a5201f424689fc817b01f4048c091002e001a02ec3e500b901be1f2806e80d30f9403440b987de03ea055c3ed01f5027e1f580fa81370fc407d409987ea03ea044c40901f502061fb80fa80eb100407d406b880a03ea031c3e701f5018620380fa80bf13bc07d4051878e03ea01ac25d0069013609c8034807310dc01a40338a4a00d2015c003006500660298018804b00249154013898e39e2007c0d701f5002600780510012193c009401d829203ea004c05f0d4600243198613003a07dc0f9866d0b42005200ec05f230e00ec64290b28013002410c8063069e00aa004d0f500be1a8c309809b0072017c8c3867504f2018c2ab916d003a00940f681f70cda002403580fb0d820772004c093009a05fc00480db1d3d))) (q (ReplayFast.packedGroup 6 0x1c0058009146e00440ac8005001e01ec0338ec1020a00aa00ac00700020f8403a80070016002451b800100220014007807b0062019c7608ebd0a163a02007c0070016002451b80270002039c07480df01da014400b8f1a800b00240138001001600440038005001e03a400b80de8003001c85980150016004400f80bb0966001c04380b9016a043c2588067020a00043b2803100124aa431486790c0600641558f8d0c1203f200cc007146e00448ff80ff00ea013c0158d0501d23b0200ac01f017609b425980010032005403a8ff08033021c000801f0eca19e418481911f1618240fe400b800e002c010838d0032106c1d28083083900660058021006602ec01d80e10962114c01390fa801702ec01980110002001c00c831d003600d40b0801d0046036c859800b020a01d45ac4023800e0e34248905b0199007600080390129006e0268000803300cc04380010cf21a1a008c0890176001c00f84b1096603ec8de8062801b021c008400180120002002ca37001e039c0768f1b1e2a027c716400180e201d400080050ab601a2002c00d0032006c0068001030e036c03a800509d6023c2f58090800b006c00084eb00020014003855b146e030400d8075017e02bc001807f0e5e3f44799875926be032c1ae401b801a001c000855b000a28dc060810f010e02f4035818701b6024c01f80e30152006c03a804480370ab40b9810d1d663aac2d68e98800b00340008093000e001407c803700363abc00982ac8037003400cc187003100160008093000a3abc00f80870172029431380670961004e00f80870826004a006c087000e02e4053800d003a00460808612801b021c05c801f0c4e12c4000855b0126001c0218067014a02dc071400180020394006802d0036001c29491590022021c05c8627014e21bc13680eb00ce3aec0ec815d1ca6050474a401b80020394006802d010e001c05c80dd0c4e043c437806708260414002400d800203942948087005e022400080e5010e017c05c80dd0c4e018c437400580ea033a000c093000e00340028029011202a400080890a52054c02f80810ad6008c25c801b021601943c2902f007a02647838e751e1e398201ece1b1bbe3c3c6eb40238112017c0318022805302240148007000a003404980a907c2000406e8023010a019c70e80991e110006001803f00b62b3461d80c9000210a45974029800e00340168027186617b401489d8800b001c00680db030e001401e802d265900f600f8087005f03ec009c0c7096100160068093003e021c00380b90c4e12cc258810f01b2019c209802f1cf23874759806f013a1e1402e902f000900360498087000e003401e801f0026043c0204013803e021c05c8627096210340338012807b0034049803c8087468c023403d810e001c00f80b90c4e029c25884b300be019c01e401380263c2201ecf09021e004a011c085009500460438007255204ac011400d801a020400680930112054c00880fb00be018400dc10715b1004600f8089000e12c40088a3700d61fca006c02d042600b402d80930532473400d803d001a04cc74992510a72130c26287471f3a2ba2006c01f005a021c096800d017e010606384b2807b00b403b80c1025a02fc006402d810e435200dc52f0532001c51b802d007a006a016c007146e016c8e6852f0532024c01686450d2200f63f38fd1018601b2016c007010e016457480db017a01d4636806b18de00dc4b5858101aa00f425e8e748033036c02085eb01a100367578042801701ac07b40018002000c5254001803200342d885ab0002160413e82b30c86169c016868b057201243e38783099e002a024c087000e00fc029849507c2012473d402d803200b43f3827d0e76001c372803e805b000400c864304fa16043e38fd11f5602fc003803f092a030200cc00d00aa0064000858104fa17ec2fe8643065e04448fd80d30146015c29787590f8e124c264802d0166137a006c019000209f42fd85fd00e63e3c378800c80e7000403980170b0209f43218007007e01442db87af0f6a1f1c36484bf058501ce00085f30be203142f5809680a700fc24a80c100fa043c25e84bf1cf5012608780c0803317b4000c5f30002009c04d400b800e00fa000c027065e000413e85fb0bfa190c00582fb00a616bc0e7804923f601cc7cb85e121223eac0d0808b1a060d6c3ac85711e42132405880f301de006437c8499026a0da403c87208117000402980731f2e44a2039c6430bfa17ec00085af009247ec197827d0eb61fa41ae835b1a2e0994118829b0e5e0cd426480b1020603ba024c32f0091014e197827d1f1e012639d85cf1fa21d6c856400b865e09f42f8800b1f1e173c3ad835b010e4e0a005c32f04fa17ec2fe86430b5e01243a387451f2e173c3ac91fb06ba14ec00540498c8617f42fd800100aa16bc039807500a6012405740538c8617f42fd800100aa16bc039832f04fa17c40248053010e4e0c050407384fa0a6c039862122f21b64397826521120cd405884c901de05cc07a85092176014e0038b3280170cbc13e87470a3e1d147cb85e10fda1d647d580ad1a2e0d74078835a800317c4000802701ae0232000c27d0bfa190c197811300a60004005808b252a18842e781a90eb61504961835a822717c408a811301660cbc13e85fb0bfa) (q (ReplayFast.packedGroup 1 0x14a4008857d0049001616b8001817600040028109015500160028001001a02ec04282151a9a1242002c0010202021c0098612800301d4000805f002a) (ReplayFast.packedGroup 0 0x87017a000403a80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37453 : (runProg 6 (evenMask 217) (s37453,get4 s37453 0) p37453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h106 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4035 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5309 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1833 44),(R Z5721 u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2856 120),Z6809,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4603,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u57 Z1248 57),(R Z5414 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5862,Z2052,Z2052⟩,⟨(R u126 Z3202 126),(R Z7305 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z551,Z4812,Z551,Z551⟩,⟨(R (R Z1469 u30 30) u61 61),Z5513,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 (R Z2266 u42 42) 44),(R Z6228 u116 116),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3455,(R (R Z7768 u28 28) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z811,Z5200,Z811,Z811⟩,⟨(R u1 Z1677 1),Z5607,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),Z6508,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4259,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5340,Z1076,Z1076⟩,⟨Z1871,(R Z5743 u117 117),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6858,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4675,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,Z5435,Z1322,Z1322⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6000,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3291 126),(R Z7447 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z593,Z4833,Z593,Z593⟩,⟨(R u126 Z1541 126),Z5533,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2346,Z6296,Z2346,Z2346⟩,Z3521⟩,⟨⟨Z881,Z5228,Z881,Z881⟩,⟨(R Z1738 u42 42),Z5636,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6584,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4371,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,(R Z5359 u117 117),Z1119,Z1119⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5805,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6949 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4773,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1364 u28 28),Z5457,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2194 44),Z6072,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3325,(R Z7486 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z654 14),Z4853,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u79 Z1582 79),(R Z5562 u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2425 u15 15),(R Z6364 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3579⟩,⟨⟨(R u84 Z906 84),Z5252,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1758 106),Z5661,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2658,Z6672,Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4453 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1182,(R Z5393 u117 117),Z1182,Z1182⟩,⟨(R Z1973 u118 118),(R Z5833 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3060 121),Z7138,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4793,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1426,Z5488,Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z6152,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3384,Z7599,Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4882,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1637,Z5587,Z1637,Z1637⟩,⟨Z2463,Z6440,Z2463,Z2463⟩,Z3620⟩,⟨⟨Z958,Z5283,Z958,Z958⟩,⟨(R (R Z1816 u67 67) u103 103),Z5688,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2735,(R Z6762 u116 116),Z2735,Z2735⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4195,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,Z5320,Z1027,Z1027⟩,⟨Z1837,Z5726,Z1837,Z1837⟩,⟨(R u120 Z2924 120),(R Z6839 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4621,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u121 Z1270 121),Z5420,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2067,(R Z5871 u117 117),Z2067,Z2067⟩,⟨Z3211,(R Z7330 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z559 44),Z4817,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1481,(R Z5517 u117 117),Z1481,Z1481⟩,⟨Z2308,Z6244,Z2308,Z2308⟩,⟨Z3470,(R Z7780 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),Z5208,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5620,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6528 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3729⟩⟩,⟨⟨⟨Z35,Z4283,Z35,Z35⟩,⟨Z1082,Z5345,Z1082,Z1082⟩,⟨Z1879,Z5790,Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z6872 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4691,Z387,Z387⟩,⟨(R Z1336 u122 122),(R Z5439 u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2126 121),Z6020,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7453,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4838,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1554,(R Z5538 u117 117),Z1554,Z1554⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6312 u28 28),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3547⟩,⟨⟨(R Z887 u20 20),Z5235,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1743 106),Z5641,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2619,Z6604,Z2619,Z2619⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4399,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),Z5366,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1928,(R Z5812 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3032 57),(R Z6980 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z480,Z4778,Z480,Z480⟩,⟨Z1384,Z5463,Z1384,Z1384⟩,⟨Z2202,Z6092,Z2202,Z2202⟩,⟨Z3339,(R Z7578 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4858,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u79 Z1589 79),Z5567,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u79 Z2431 79),Z6380,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3594⟩,⟨⟨Z910,Z5259,Z910,Z910⟩,⟨Z1787,Z5674,Z1787,Z1787⟩,⟨(R Z2662 u116 116),(R Z6704 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4485,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5398,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1981 7),(R Z5839 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7193,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z525 79),Z4798,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u84 Z1431 84),Z5493,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2248 44),Z6176,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3390,(R Z7676 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z770 14),Z4887,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1650,Z5592,Z1650,Z1650⟩,⟨Z2484,(R Z6456 u28 28),Z2484,Z2484⟩,Z3641⟩,⟨⟨(R u84 Z999 84),Z5291,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1821,Z5693,Z1821,Z1821⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6777 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4227,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,Z5326,Z1046,Z1046⟩,⟨Z1851,Z5732,Z1851,Z1851⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4635 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5968,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7360 u28 28) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z574,Z4824,Z574,Z574⟩,⟨Z1495,Z5523,Z1495,Z1495⟩,⟨(R (R Z2319 u46 46) u61 61),Z6260,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3495,(R Z7801 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z849 65),Z5214,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5625,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),(R Z6548 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4311,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u54 Z1089 54),Z5350,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1894,Z5795,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6902,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4715 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1340 u122 122),Z5446,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6040,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7458,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4843,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1564,Z5552,Z1564,Z1564⟩,⟨Z2402,Z6328,Z2402,Z2402⟩,Z3564⟩,⟨⟨Z895,Z5240,Z895,Z895⟩,⟨Z1750,(R Z5649 u117 117),Z1750,Z1750⟩,⟨Z2632,Z6632,Z2632,Z2632⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5382,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1940 54),Z5818,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3046 121),Z7001,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4783,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1391,(R Z5477 u117 117),Z1391,Z1391⟩,⟨Z2226,Z6112,Z2226,Z2226⟩,⟨Z3353,(R Z7589 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4871,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u79 Z1598 79),(R Z5573 u117 117),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2439,Z6404,Z2439,Z2439⟩,Z3609⟩,⟨⟨(R Z938 u20 20),Z5263,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z5679,Z1791,Z1791⟩,⟨Z2668,Z6720,Z2668,Z2668⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4497 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5403,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1990 7),(R Z5848 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7242,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z532 79),Z4802,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u84 Z1437 84),(R Z5499 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2252 44),Z6192,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3427,(R Z7734 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z774 14),Z4892,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1656,Z5597,Z1656,Z1656⟩,⟨Z2500,Z6472,Z2500,Z2500⟩,Z3647⟩,⟨⟨(R u84 Z1007 84),Z5297,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,(R Z5698 u117 117),Z1825,Z1825⟩,⟨Z2825,Z6784,Z2825,Z2825⟩,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4239 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5333,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z1867 u116 116),Z5738,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2941 57),Z6851,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4655,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,Z5430,Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z5984,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3258,Z7414,Z3258,Z3258⟩⟩,⟨⟨Z583,Z4829,Z583,Z583⟩,⟨(R u126 Z1530 126),Z5527,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,Z6276,Z2336,Z2336⟩,⟨Z3503,(R Z7825 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),Z5222,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5631,Z1712,Z1712⟩,⟨Z2576,(R Z6568 u28 28),Z2576,Z2576⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4347,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5355,Z1105,Z1105⟩,⟨(R (R Z1919 u69 69) u103 103),Z5800,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3018,Z6933,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4769,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6056,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨Z3319,Z7469,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z641 79),Z4848,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1574 u15 15),Z5558,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2413,Z6348,Z2413,Z2413⟩,Z3572⟩,⟨⟨(R u84 Z902 84),Z5247,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z5656,Z1754,Z1754⟩,⟨Z2651,Z6652,Z2651,Z2651⟩,Z3806⟩⟩,⟨⟨⟨Z141,Z4439,Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5386 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R Z5824 u117 117),Z1963,Z1963⟩,⟨(R u121 Z3056 121),Z7044,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4788,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u84 Z1422 84),Z5483,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2235,Z6128,Z2235,Z2235⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4876,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5580,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2448 u103 103),Z6420,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3615⟩,⟨⟨Z943,Z5278,Z943,Z943⟩,⟨Z1805,(R Z5683 u117 117),Z1805,Z1805⟩,⟨(R u54 Z2720 54),Z6749,(R u54 Z2720 54),(R u54 Z2720 54)⟩,Z3863⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4539 u117 117),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5408 u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7263 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z546,Z4807,Z546,Z546⟩,⟨Z1443,Z5508,Z1443,Z1443⟩,⟨(R u44 Z2262 44),Z6208,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3445,(R Z7741 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z791 79),(R Z4900 u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1663 1),Z5602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,Z6492,Z2504,Z2504⟩,Z3663⟩,⟨⟨(R u84 Z1017 84),Z5302,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1829 44),Z5707,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2840,Z6788,Z2840,Z2840⟩,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4043,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5312,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1834,Z5723,Z1834,Z1834⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6830,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z4607 u117 117),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u57 Z1254 57),Z5417,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2053 u56 56),(R Z5864 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3203 126),(R Z7310 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u44 Z553 44),Z4813,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5514,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2267 44),Z6232,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3456,Z7769,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),Z5201,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1678 1),Z5617,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),Z6512,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5341,Z1077,Z1077⟩,⟨Z1873,Z5745,Z1873,Z1873⟩,⟨(R u121 Z2954 121),(R Z6861 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4679 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1325,Z5436,Z1325,Z1325⟩,⟨(R u121 Z2121 121),Z6004,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7448 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4834 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1544 126),Z5534,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2377 126),Z6300,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩,⟨⟨Z882,Z5230,Z882,Z882⟩,⟨Z1739,Z5637,Z1739,Z1739⟩,⟨(R (R Z2611 u118 118) u122 122),Z6592,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4379,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u118 118),Z5361,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z6960,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z469,Z4775,Z469,Z469⟩,⟨(R Z1365 u28 28),Z5458,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2195 44),Z6076,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z657 14),Z4854,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1583,Z5564,Z1583,Z1583⟩,⟨(R Z2427 u15 15),Z6368,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3589⟩,⟨⟨Z907,(R Z5254 u117 117),Z907,Z907⟩,⟨Z1761,Z5662,Z1761,Z1761⟩,⟨Z2659,Z6680,Z2659,Z2659⟩,Z3830⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4455 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1184,Z5395,Z1184,Z1184⟩,⟨(R Z1974 u118 118),(R Z5834 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3069,(R Z7186 u116 116),Z3069,Z3069⟩⟩,⟨⟨(R u79 Z520 79),Z4794,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u84 Z1428 84),Z5489,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2240 u108 108),Z6160,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3385,(R Z7621 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4883,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1640,Z5589,Z1640,Z1640⟩,⟨(R u44 Z2472 44),(R Z6444 u116 116),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3632⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5286,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5689 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2745 u61 61),Z6764,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4197,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,Z5321,Z1032,Z1032⟩,⟨(R u44 Z1838 44),(R Z5728 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6840 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z303 7),Z4623,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1271 121),Z5422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2068 120),Z5956,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3231,Z7344,Z3231,Z3231⟩⟩,⟨⟨(R u44 Z561 44),Z4819,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1484,Z5519,Z1484,Z1484⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3471,Z7788,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),Z5209,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5621 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6532,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4291,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 Z1083 54),Z5346,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R Z6876 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4695 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u122 122),Z5441,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2128 121),(R Z6024 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z7454,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4840,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1555,Z5540,Z1555,Z1555⟩,⟨(R u126 Z2388 126),Z6316,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3548⟩,⟨⟨(R u84 Z891 84),Z5236,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,Z5642,Z1744,Z1744⟩,⟨Z2620,Z6612,Z2620,Z2620⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4403,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),Z5367,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1931,(R Z5813 u117 117),Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z6983,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z481 106),Z4779,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1388,Z5473,Z1388,Z1388⟩,⟨Z2204,(R Z6096 u116 116),Z2204,Z2204⟩,⟨Z3341,Z7580,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4868,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u79 Z1591 79),(R Z5568 u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2433,Z6384,Z2433,Z2433⟩,Z3595⟩,⟨⟨Z915,Z5260,Z915,Z915⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨(R Z2663 u116 116),Z6708,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4489,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5399 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),Z5841,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7200 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z526 79),Z4799,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1432,(R Z5495 u117 117),Z1432,Z1432⟩,⟨(R u44 Z2249 44),Z6180,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3422,(R (R Z7695 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z771 14),Z4888,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1653,Z5593,Z1653,Z1653⟩,⟨Z2489,Z6460,Z2489,Z2489⟩,Z3642⟩,⟨⟨(R u84 Z1001 84),Z5292,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,(R Z5694 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6780,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4229,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,Z5327,Z1047,Z1047⟩,⟨Z1857,Z5733,Z1857,Z1857⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6848,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4643,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z3254,Z7367,Z3254,Z3254⟩⟩,⟨⟨Z575,Z4825,Z575,Z575⟩,⟨Z1496,Z5524,Z1496,Z1496⟩,⟨(R (R Z2320 u46 46) u61 61),Z6264,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,(R Z7810 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),Z5216,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6552 u28 28),Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4315,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u54 Z1092 54),Z5351,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1895,Z5796,Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6906,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4719 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6044,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u126 Z3306 126),(R Z7459 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4844,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1566,Z5553,Z1566,Z1566⟩,⟨Z2404,Z6332,Z2404,Z2404⟩,Z3566⟩,⟨⟨Z897,Z5241,Z897,Z897⟩,⟨Z1751,Z5652,Z1751,Z1751⟩,⟨Z2634,Z6636,Z2634,Z2634⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4419,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5383,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R Z5819 u117 117),Z1951,Z1951⟩,⟨(R u121 Z3047 121),(R Z7020 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,Z4785,Z493,Z493⟩,⟨Z1392,Z5480,Z1392,Z1392⟩,⟨Z2230,Z6116,Z2230,Z2230⟩,⟨Z3355,(R Z7590 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4872 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1601 u87 87),Z5575,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u79 Z2440 79),Z6408,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3610⟩,⟨⟨(R Z940 u20 20),(R Z5264 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1793,Z5680,Z1793,Z1793⟩,⟨Z2669,Z6722,Z2669,Z2669⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4527,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1219 84),(R Z5404 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1992 7),(R Z5849 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7255 u28 28) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z535,Z4804,Z535,Z535⟩,⟨(R u84 Z1438 84),Z5502,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2259 44),(R Z6196 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3428,(R Z7735 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z777,Z4893,Z777,Z777⟩,⟨Z1657,Z5599,Z1657,Z1657⟩,⟨(R Z2501 u108 108),Z6476,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3649⟩,⟨⟨(R u84 Z1008 84),Z5298,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z1826 44),Z5701,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2836,Z6785,Z2836,Z2836⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5334,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5739 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2945 57),Z6853,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4659 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5431,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5988,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3259,(R Z7444 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z584,Z4830,Z584,Z584⟩,⟨(R u126 Z1533 126),(R Z5528 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3505,(R Z7830 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z859,Z5223,Z859,Z859⟩,⟨(R Z1733 u42 42),Z5632,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2584 u58 58),Z6572,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5356,Z1108,Z1108⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5801,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3019 57),Z6935,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4770,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨Z3321,(R Z7472 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z644,Z4850,Z644,Z644⟩,⟨(R Z1577 u15 15),Z5559,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2415,Z6352,Z2415,Z2415⟩,Z3574⟩,⟨⟨(R u84 Z903 84),Z5249,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1755 106),Z5657,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2652,Z6656,Z2652,Z2652⟩,Z3808⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4443,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),Z5389,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1965,Z5826,Z1965,Z1965⟩,⟨(R u121 Z3057 121),(R Z7058 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4790,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1423,(R Z5484 u117 117),Z1423,Z1423⟩,⟨(R Z2236 u108 108),Z6136,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3373,(R (R Z7595 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4877,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5582 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6424,Z2454,Z2454⟩,Z3616⟩,⟨⟨(R u84 Z945 84),Z5279,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5685,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u54 Z2722 54),Z6753,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3864⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4547,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1235,Z5410,Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z5856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),(R Z7276 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z547,Z4808,Z547,Z547⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6212,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3451,(R Z7749 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z794 79),Z4903,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u1 Z1666 1),Z5603,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u108 108),(R Z6496 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3689⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5303 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1830,Z5718,Z1830,Z1830⟩,⟨Z2842,(R Z6791 u116 116),Z2842,Z2842⟩,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4047,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5314,Z1023,Z1023⟩,⟨(R u44 Z1835 44),Z5724,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2912 120),Z6831,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4615,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),Z5418,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2054 u56 56),(R Z5865 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3209 126),(R Z7322 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u44 Z555 44),Z4814,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5515,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 (R Z2268 u42 42) 44),Z6236,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨Z3458,Z7777,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),Z5202,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z5618,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6516,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4267,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5343,Z1079,Z1079⟩,⟨Z1874,(R Z5748 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2955 121),Z6864,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4685,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1328,Z5437,Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6008,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3293 126),(R Z7450 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4836,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1547 u78 78),Z5535,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6304,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3545⟩,⟨⟨Z884,(R Z5231 u117 117),Z884,Z884⟩,⟨(R u106 Z1740 106),Z5638,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6596 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4387,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),Z5364,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1925,(R Z5807 u117 117),Z1925,Z1925⟩,⟨(R u57 Z3030 57),(R Z6961 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4776,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1372,(R Z5460 u117 117),Z1372,Z1372⟩,⟨(R u44 Z2196 44),Z6080,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3328,(R (R Z7529 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z663 14),(R Z4855 u117 117),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u79 Z1585 79),Z5565,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2428,Z6372,Z2428,Z2428⟩,Z3591⟩,⟨⟨Z908,Z5256,Z908,Z908⟩,⟨Z1765,Z5672,Z1765,Z1765⟩,⟨(R Z2660 u116 116),(R Z6684 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4463,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1196,Z5396,Z1196,Z1196⟩,⟨(R Z1975 u118 118),Z5837,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3071,Z7191,Z3071,Z3071⟩⟩,⟨⟨Z522,(R Z4795 u117 117),Z522,Z522⟩,⟨(R u84 Z1429 84),(R Z5490 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2241,Z6168,Z2241,Z2241⟩,⟨Z3386,(R Z7630 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z754 79),Z4884,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1643,Z5590,Z1643,Z1643⟩,⟨(R (R Z2478 u46 46) u64 64),Z6448,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u84 Z997 84),(R Z5288 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6769 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4199,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,(R Z5323 u117 117),Z1041,Z1041⟩,⟨Z1845,Z5730,Z1845,Z1845⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6841 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4627,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2070 120),Z5960,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7355 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z564 44),Z4820,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1487,Z5520,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z6252,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z7794 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),Z5210,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5623,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6536 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4295,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u54 Z1086 54),Z5347,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1888,(R Z5792 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z6881 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4703,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1338 u122 122),Z5443,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2171 106),Z6028,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3303 126),Z7455,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,Z4841,Z599,Z599⟩,⟨Z1557,Z5541,Z1557,Z1557⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6320,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3550⟩,⟨⟨(R u84 Z892 84),Z5238,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 Z1746 106),Z5646,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2623,Z6620,Z2623,Z2623⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4405 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5369 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u54 Z1934 54),Z5816,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3034 57),(R Z6998 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4780 u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1389,Z5474,Z1389,Z1389⟩,⟨Z2207,Z6100,Z2207,Z2207⟩,⟨Z3351,Z7582,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4869,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1592,Z5570,Z1592,Z1592⟩,⟨(R u79 Z2434 79),Z6392,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3596⟩,⟨⟨Z917,Z5261,Z917,Z917⟩,⟨Z1789,(R Z5676 u117 117),Z1789,Z1789⟩,⟨(R Z2664 u116 116),(R Z6712 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4491,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1206 u56 56),Z5401,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1986 7),Z5842,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7217 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z529,Z4800,Z529,Z529⟩,⟨(R u84 Z1434 84),Z5497,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2250 44),Z6184,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3424,Z7697,Z3424,Z3424⟩⟩,⟨⟨(R u14 Z772 14),Z4889,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1654,(R Z5594 u117 117),Z1654,Z1654⟩,⟨Z2490,Z6464,Z2490,Z2490⟩,Z3644⟩,⟨⟨(R u84 Z1002 84),(R Z5294 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1823 44),Z5696,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6782,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,Z5328,Z1049,Z1049⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5734 u117 117),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),Z6849,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4647,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5427 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3255,(R Z7381 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z577,Z4826,Z577,Z577⟩,⟨Z1498,Z5525,Z1498,Z1498⟩,⟨(R Z2321 u61 61),Z6268,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,(R Z7815 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R Z5218 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5628 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2567 54),(R Z6560 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u54 Z1095 54),Z5352,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1897,Z5797,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z6922 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4731,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,Z5448,Z1353,Z1353⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6048,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3317,Z7461,Z3317,Z3317⟩⟩,⟨⟨(R Z625 u15 15),(R Z4845 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1568,Z5554,Z1568,Z1568⟩,⟨Z2407,Z6340,Z2407,Z2407⟩,Z3569⟩,⟨⟨Z899,(R Z5243 u117 117),Z899,Z899⟩,⟨(R u106 Z1752 106),Z5654,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2635,Z6644,Z2635,Z2635⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5384,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R u121 Z3048 121),(R Z7025 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,Z4786,Z503,Z503⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨Z2232,Z6120,Z2232,Z2232⟩,⟨Z3357,(R Z7591 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4874,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u79 Z2443 79),(R Z6412 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3613⟩,⟨⟨(R Z941 u20 20),Z5266,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1794,Z5681,Z1794,Z1794⟩,⟨Z2674,(R Z6738 u28 28),Z2674,Z2674⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4531,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5406,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1993 7),Z5852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7258,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u79 Z538 79),Z4805,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1439,(R Z5504 u117 117),Z1439,Z1439⟩,⟨(R u44 Z2260 44),Z6200,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3430,(R Z7736 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z783 u15 15),Z4897,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1658,Z5600,Z1658,Z1658⟩,⟨(R Z2502 u108 108),Z6484,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3651⟩,⟨⟨(R u84 Z1010 84),(R Z5299 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1827 44),(R Z5703 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2837,Z6786,Z2837,Z2837⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4251,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5336 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5741,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2946 57),(R Z6854 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4667,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5432,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5992 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3260,(R Z7445 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z586,Z4831,Z586,Z586⟩,⟨(R u126 Z1535 126),Z5530,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2344,(R Z6288 u116 116),Z2344,Z2344⟩,⟨Z3517,Z7831,Z3517,Z3517⟩⟩,⟨⟨Z864,Z5224,Z864,Z864⟩,⟨(R Z1734 u42 42),Z5633,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2596,Z6576,Z2596,Z2596⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4363,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z5357,Z1113,Z1113⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5802,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,Z4771,Z436,Z436⟩,⟨Z1361,Z5455,Z1361,Z1361⟩,⟨(R u44 Z2191 44),(R Z6064 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3322,(R Z7477 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4851,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R Z1578 u15 15),Z5560,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2418,Z6356,Z2418,Z2418⟩,Z3575⟩,⟨⟨(R u84 Z904 84),Z5250,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1756 106),Z5658,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2655,Z6664,Z2655,Z2655⟩,Z3809⟩⟩,⟨⟨⟨Z163,Z4447,Z163,Z163⟩,⟨(R u7 Z1148 7),Z5390,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z5827,Z1968,Z1968⟩,⟨(R u121 Z3058 121),(R Z7072 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z516 u15 15),Z4791,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1424,Z5486,Z1424,Z1424⟩,⟨(R Z2237 u108 108),Z6144,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,(R Z7596 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4879 u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5583 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),Z6428,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3618⟩,⟨⟨(R u84 Z947 84),Z5280,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5686,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u54 Z2723 54),(R Z6754 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3866⟩⟩,⟨⟨⟨Z270,Z4595,Z270,Z270⟩,⟨(R u57 Z1239 57),Z5411,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z5858 u117 117),Z2030,Z2030⟩,⟨(R u126 Z3198 126),(R Z7297 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,(R Z4809 u117 117),Z548,Z548⟩,⟨Z1461,Z5510,Z1461,Z1461⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6216,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3452,(R (R Z7752 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z803,Z5196,Z803,Z803⟩,⟨(R u1 Z1672 1),(R Z5604 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u108 108),Z6500,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3690⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5305,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1831,Z5719,Z1831,Z1831⟩,⟨Z2843,Z6807,Z2843,Z2843⟩,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4191,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z5319,Z1025,Z1025⟩,⟨(R u44 Z1836 44),Z5725,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2914 120),Z6833,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4619,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1268 121),Z5419,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2055 u56 56),Z5868,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R (R Z3210 u118 118) u122 122) 126),Z7323,(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩⟩,⟨⟨Z557,Z4815,Z557,Z557⟩,⟨(R (R Z1472 u30 30) u61 61),Z5516,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,Z6240,Z2295,Z2295⟩,⟨Z3469,Z7779,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z823 1),(R Z5204 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5619,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6524,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3727⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4279,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u54 Z1080 54),Z5344,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1876,(R Z5749 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2956 121),(R Z6867 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4687,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1331,Z5438,Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z6012,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3294 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4837,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6308,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R Z885 u20 20),Z5234,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,(R Z5639 u117 117),Z1741,Z1741⟩,⟨Z2613,Z6600,Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4391,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),Z5365,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u54 Z1927 54),Z5810,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3031 57),Z6962,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4777,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1373,Z5462,Z1373,Z1373⟩,⟨(R u44 Z2198 44),Z6084,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3333,(R Z7568 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4857,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1586,Z5566,Z1586,Z1586⟩,⟨Z2430,Z6376,Z2430,Z2430⟩,Z3593⟩,⟨⟨Z909,Z5257,Z909,Z909⟩,⟨Z1773,Z5673,Z1773,Z1773⟩,⟨(R Z2661 u116 116),Z6688,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨Z182,Z4467,Z182,Z182⟩,⟨(R Z1203 u20 20),Z5397,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1976 u118 118),Z5838,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u44 Z3079 44),(R Z7192 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z523,Z4797,Z523,Z523⟩,⟨Z1430,Z5492,Z1430,Z1430⟩,⟨(R u44 Z2247 44),Z6172,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3388,(R (R Z7650 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z758,(R Z4885 u117 117),Z758,Z758⟩,⟨Z1649,Z5591,Z1649,Z1649⟩,⟨Z2482,Z6452,Z2482,Z2482⟩,Z3635⟩,⟨⟨(R u84 Z998 84),Z5290,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 Z1820 44),Z5692,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6770,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4203,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,Z5325,Z1044,Z1044⟩,⟨Z1848,Z5731,Z1848,Z1848⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6843 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4631,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2073 120),Z5964,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7359 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z573,(R Z4822 u117 117),Z573,Z573⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6256 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z847 65),Z5211,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5624,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z6544 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4307,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5348 u117 117),Z1088,Z1088⟩,⟨Z1893,Z5794,Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z6891 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4707,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u122 122),Z5445,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2180 106),Z6036,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7456,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z605 14),Z4842,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1560,Z5551,Z1560,Z1560⟩,⟨Z2401,Z6324,Z2401,Z2401⟩,Z3563⟩,⟨⟨(R u84 Z894 84),Z5239,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1749 106),(R Z5648 u117 117),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2626,Z6628,Z2626,Z2626⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4407 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z5371,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5817,Z1937,Z1937⟩,⟨(R u121 Z3045 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4782,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1390,Z5475,Z1390,Z1390⟩,⟨Z2215,Z6104,Z2215,Z2215⟩,⟨Z3352,(R Z7588 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4870,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u79 Z1595 79),Z5571,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2437 79),Z6400,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3606⟩,⟨⟨Z932,Z5262,Z932,Z932⟩,⟨Z1790,Z5678,Z1790,Z1790⟩,⟨Z2665,Z6716,Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4495,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5402,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1987 7),Z5846,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7240,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z531 79),Z4801,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u84 Z1435 84),Z5498,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2251 44),Z6188,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3425,Z7699,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z773 14),(R Z4890 u117 117),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1655,Z5596,Z1655,Z1655⟩,⟨Z2495,Z6468,Z2495,Z2495⟩,Z3645⟩,⟨⟨(R u84 Z1004 84),Z5296,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1824,Z5697,Z1824,Z1824⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6783 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4235,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,Z5329,Z1054,Z1054⟩,⟨(R Z1866 u108 108),Z5737,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2940 57),Z6850,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4651,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1282,Z5429,Z1282,Z1282⟩,⟨(R u57 Z2097 57),Z5980,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3257,(R Z7413 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z580,Z4827,Z580,Z580⟩,⟨Z1499,Z5526,Z1499,Z1499⟩,⟨Z2332,Z6272,Z2332,Z2332⟩,⟨Z3501,(R Z7821 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),Z5221,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5630,Z1706,Z1706⟩,⟨(R u54 Z2573 54),(R (R Z6564 u28 28) u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4343,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,Z5354,Z1103,Z1103⟩,⟨Z1902,(R Z5798 u117 117),Z1902,Z1902⟩,⟨(R (R u121 Z2964 121) u122 122),Z6926,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4768,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R Z5450 u117 117),Z1355,Z1355⟩,⟨(R (R u106 Z2187 106) u122 122),Z6052,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3318,(R Z7466 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z637 79),Z4847,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1571,(R Z5555 u117 117),Z1571,Z1571⟩,⟨Z2412,(R Z6344 u116 116),Z2412,Z2412⟩,Z3570⟩,⟨⟨(R u84 Z901 84),Z5246,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1753 106),Z5655,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2637,(R Z6648 u116 116),Z2637,Z2637⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4435,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5385,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z5822,Z1957,Z1957⟩,⟨(R u121 Z3055 121),(R Z7043 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z509,Z4787,Z509,Z509⟩,⟨Z1421,Z5482,Z1421,Z1421⟩,⟨Z2233,Z6124,Z2233,Z2233⟩,⟨Z3359,(R Z7592 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4875,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1614,(R Z5577 u117 117),Z1614,Z1614⟩,⟨(R u79 Z2446 79),Z6416,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3614⟩,⟨⟨(R Z942 u20 20),Z5267,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1799,Z5682,Z1799,Z1799⟩,⟨Z2680,Z6739,Z2680,Z2680⟩,Z3862⟩⟩,⟨⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R u120 Z1223 120),Z5407,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1995 7),(R Z5853 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7262,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4806,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1440 84),(R Z5505 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2261 44),Z6204,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3443,(R (R Z7739 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z790 79),(R Z4899 u117 117),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1659,Z5601,Z1659,Z1659⟩,⟨(R Z2503 u108 108),(R Z6488 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3661⟩,⟨⟨(R u84 Z1013 84),Z5301,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1828,(R Z5704 u117 117),Z1828,Z1828⟩,⟨Z2839,Z6787,Z2839,Z2839⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4255,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5338,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5742,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2947 57),Z6856,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4671,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5996,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3261,(R Z7446 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z589,Z4832,Z589,Z589⟩,⟨(R u126 Z1539 126),Z5531,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3519,(R Z7852 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z873,Z5227,Z873,Z873⟩,⟨(R Z1736 u42 42),(R Z5634 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6580,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4367,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5358,Z1114,Z1114⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5803 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3021 57),Z6937,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,Z4772,Z440,Z440⟩,⟨(R Z1363 u28 28),Z5456,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2193 44),Z6068,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3323,(R Z7481 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z653 14),Z4852,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1580,Z5561,Z1580,Z1580⟩,⟨(R Z2423 u15 15),Z6360,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3577⟩,⟨⟨(R u84 Z905 84),Z5251,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,(R Z5659 u117 117),Z1757,Z1757⟩,⟨Z2657,(R Z6668 u116 116),Z2657,Z2657⟩,Z3820⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4451,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),Z5391,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u118 118),Z5831,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3059 121),(R Z7097 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4792,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u84 Z1425 84),Z5487,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2238 u108 108),Z6148,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3382,Z7597,Z3382,Z3382⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4881,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),Z6432,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3619⟩,⟨⟨(R u84 Z952 84),(R Z5281 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1815 u67 67),Z5687,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u54 Z2729 54),Z6755,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3868⟩⟩,⟨⟨⟨Z292,Z4599,Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z5413 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,(R Z5859 u117 117),Z2035,Z2035⟩,⟨(R u126 Z3199 126),Z7300,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u44 Z550 44),Z4811,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1464,Z5512,Z1464,Z1464⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6224,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3454,(R Z7753 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z5197,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u1 Z1674 1),Z5606,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6504,Z2507,Z2507⟩,Z3691⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5308 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 Z1832 44),Z5720,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2848 u56 56),(R Z6808 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4031⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37453 ok37453)
