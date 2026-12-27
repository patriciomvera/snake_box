import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 1044949475108126800) (lf 90117)) (node (lf 1335331) (lf 112155286781976) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8412724203990356328502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 7305793433487435923464) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9740205143287027277830) (lf 85771235688476) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 7822239228152575868956) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 1026938369496236096) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 6124994653782087483412) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1116992772475125814) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 918828887084318764) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 9150612004428334268512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 50029859676187) (lf 1117010364392734806) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814629418) (lf 1116991671687970868) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 6051198663690790535176) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309887) (lf 107762877841476) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 94567060045835) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 117653516124184) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 123151745351738) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 720657313635139596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95117487743109) (lf 94567060275244) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 918820090991345692) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1117004865827602504) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 87970863235092) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 136348770959418) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 1116987273641525292) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101255893) (lf 134700913049622) (lf 15101255893) (lf 15101255893)) (node (lf 3408153) (lf 8191246163922941165590) (lf 3408153) (lf 3408153))) (node (node (lf 156132597514252) (lf 1117018060974129252) (lf 156132597514252) (lf 156132597514252)) (node (lf 12819292319) (lf 8412670159695316156468) (lf 12819292319) (lf 12819292319)) (node (lf 23623114846) (lf 7231799291609604079624) (lf 23623114846) (lf 23623114846)) (node (lf 3342663) (lf 8560181053094384680996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 9328607256) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1117010363385823256) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 1026938369496236090) (lf 13758980291) (lf 13758980291)) (node (lf 1851594) (lf 7674521151578461880332) (lf 1851594) (lf 1851594))) (node (node (lf 81605370723245044590002182) (lf 98965375107124) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 8265060165114212745244) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 1117018059967332424) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 882806691967041556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117110136283283) (lf 136347495432203) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8412697176895033917484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558295504352788506) (lf 134702523793446) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 765696606430642202) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 1116978477548142616) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 918834384642457654) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 909815094786473992) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 7453376409769309945894) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 123154631229464) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 8412490002516081475612) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 136347495497792) (lf 114912724082885) (lf 114912724082885)) (node (lf 1704112) (lf 7453232280287582666764) (lf 1704112) (lf 1704112))) (node (node (lf 1187857) (lf 1035926879402246196) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 8486529180390187106332) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647124) (lf 8412724220483030745172) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 8191291198819703324692) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 1026932874555457612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 98960341942324) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 5460866824533992112136) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 1044928582776586282) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 981883680853491736) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 7822338321638029361206) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 7453250292487068925960) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490145) (lf 8560181059691454447664) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286727) (lf 3375481) (lf 8191246189211708604484) (lf 286727)) (node (lf 3422871587) (lf 125351036928024) (lf 3422871587) (lf 3422871587)) (node (lf 127008023044291) (lf 9150620988537844842550) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 8560172030501967134728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 106507) (lf 963856087935844363) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 8486322014807327686684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5302214727) (lf 1117012562409111616) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 8559964871516177481748) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 9060286522) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 94562832351276) (lf 3959857203) (lf 3959857203)) (node (lf 14967038163) (lf 134700912934920) (lf 14967038163) (lf 14967038163)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 1026940568519524363) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058221) (lf 981883680853655604) (lf 12685058221) (lf 12685058221)) (node (lf 15101321423) (lf 7231790284410349322248) (lf 15101321423) (lf 15101321423)) (node (lf 3440961) (lf 1044943975939375174) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 126450682888216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 954875276826345530) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598311496) (lf 6493920523659648335884) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 112711552966797) (lf 954857684640038923) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 1026906483658850332) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 1026937269984591944) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023607) (lf 6494001592850987663380) (lf 2023607) (lf 2023607))) (node (node (lf 29139004465171) (lf 112159514787904) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447603) (lf 8265060173910305767468) (lf 103916265447603) (lf 103916265447603)) (node (lf 136354475983060) (lf 134701986873392) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162395) (lf 747685509408800794) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 1117019159478976523) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 8412679166894570913844) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 720660611901636616) (lf 15101321437) (lf 15101321437)) (node (lf 3195211) (lf 7305703377987562766374) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 9060286488) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 1026943867054456856) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 1026943867054456890) (lf 14698504387) (lf 14698504387)) (node (lf 15168258218) (lf 828747003226963980) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433745) (lf 98960878764043) (lf 1433745) (lf 1433745)) (node (lf 846773498580123788) (lf 8265096193911231774748) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107586579) (lf 9150548943038434689100) (lf 6107586579) (lf 6107586579)) (node (lf 16376365244) (lf 1044936278552674324) (lf 16376365244) (lf 16376365244))) (node (node (lf 810733704834072708) (lf 117656804573256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 9150593961442522431532) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 134702523875376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7674728324857902694426) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939732) (lf 918828887084204056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 1026920777309962294) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 6272631650169745866760) (lf 1892579) (lf 1892579)) (node (lf 3424599) (lf 8191291208715307974694) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 126452897726488) (lf 581639) (lf 581639)) (node (lf 15637733541) (lf 810733699129049116) (lf 15637733541) (lf 15637733541)) (node (lf 112713566560397) (lf 1008918473160097856) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 100059450884107) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 7527082324569524437036) (lf 12819243183) (lf 12819243183)) (node (lf 14295916693) (lf 9150621005030519259220) (lf 14295916693) (lf 14295916693)) (node (lf 3383707) (lf 7305604289999667413014) (lf 3383707) (lf 3383707))) (node (node (lf 118208171532435) (lf 981901276059746388) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322647) (lf 981883680853540916) (lf 135802505322647) (lf 135802505322647)) (node (lf 8265136760400524181660) (lf 6051162634893771505672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359031) (lf 936845490254381104) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 1116991671687872536) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 8486421108292781178934) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867797004484) (lf 7231916385199915925512) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457383) (lf 909834889216999492) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 1044942873072304196) (lf 286739)) (node (lf 12013838499) (lf 112155286831128) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 119852807749690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108013067185963174) (lf 7674755336560062316552) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1155211) (lf 1035913685262712860) (lf 1155211) (lf 1155211)) (node (lf 1044936280432230536) (lf 918820090991296540) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449731143) (lf 1117018059967332416) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 792721505279934484) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 119852807700491) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1026915279751872556) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 1103490769484300296) (lf 16577716439) (lf 16577716439)) (node (lf 3277077) (lf 936849887629803542) (lf 3277077) (lf 3277077))) (node (node (lf 8043492070650799079562) (lf 1117012563684425818) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 7822338320538517733428) (lf 1564735) (lf 1564735)) (node (lf 122610245099679) (lf 8191020976244990836744) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359043) (lf 127554087141480) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1597603) (lf 85763786211339) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 1008918473160097816) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 1026932871938015290) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 7305577262904345001996) (lf 16712016103) (lf 16712016103))) (node (node (lf 139275) (lf 1026915282100977708) (lf 139275) (lf 139275)) (node (lf 11068262641749675245580) (lf 954848888547246108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502259728) (lf 1117010363385823304) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 7453232284685629177876) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 117656804573248) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 7896161321232462676012) (lf 103916265447589) (lf 103916265447589)) (node (lf 16644833494) (lf 134704134357072) (lf 16644833494) (lf 16644833494)) (node (lf 3293467) (lf 909815095994433562) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186389) (lf 85765799510040) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 9150566944242804670516) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 7674539163777948139528) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178833) (lf 909828290939273254) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 116553869885451) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1117018059967332376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436448843) (lf 1117018059967332410) (lf 5436448843) (lf 5436448843)) (node (lf 1648378493358686254) (lf 765699906978791436) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695883) (lf 954862082686615563) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 8043744272225569259548) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 8412724216084984234060) (lf 14295916691) (lf 14295916691)) (node (lf 1818814) (lf 7674728321559367811092) (lf 1818814) (lf 1818814))) (node (node (lf 7822230220957683957892) (lf 125353654517832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091763) (lf 819754092120686644) (lf 105015777091763) (lf 105015777091763)) (node (lf 990912328639266970) (lf 134705745166440) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326247) (lf 936838893184614436) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 1008900880973791256) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 963870381587300406) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859747) (lf 828753600028393480) (lf 1859747) (lf 1859747)) (node (lf 3490139) (lf 8560181056392919564330) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 136347495104523) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 8264952078723155656732) (lf 12416508041) (lf 12416508041)) (node (lf 121510062301325) (lf 963886874261880896) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 936849886958714892) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 918834388870463542) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 9150611998930776129622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 101165808402454) (lf 3260681) (lf 3260681))) (node (node (lf 963857191810515078) (lf 1026937269984591883) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 1116991671687921716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034719) (lf 828739306377019400) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 114361558630480) (lf 3359035) (lf 3359035))) (node (node (lf 123705863954589) (lf 918834384642424856) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276495052932) (lf 8412670160794827784246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 882806691161735176) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 909835988728627270) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 126450682822680) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 136347495432250) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108012517094375590) (lf 8560289124092278980616) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 1026906483658801180) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 981896874993221704) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 909815095591780372) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 126450682773515) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 963864884029227052) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 1103492968776024076) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 7674728322658879438870) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 8486421107193269551156) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967038111) (lf 6051207670890045292552) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 936849888569327652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 98965106622488) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 1008922871206674456) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 1008922871206674490) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1908965) (lf 8559955859918876213260) (lf 1908965) (lf 1908965))) (node (node (lf 253963) (lf 1116987273641295883) (lf 253963) (lf 253963)) (node (lf 103915460059301) (lf 1026906483658915868) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432081) (lf 1026943867054456904) (lf 14027432081) (lf 14027432081)) (node (lf 25233924200) (lf 828759098391920660) (lf 25233924200) (lf 25233924200))) (node (node (lf 83418980732527781374738436) (lf 123151745286155) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 9150539918246993887276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 828755800259641370) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638229) (lf 981870486713761816) (lf 103914654638229) (lf 103914654638229)) (node (lf 97322144410151951708749891) (lf 8486529193584326639668) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1013431976714698912) (lf 792721504474628104) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342673) (lf 101166210727974) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 119855827861528) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 774704902646890524) (lf 15503515811) (lf 15503515811)) (node (lf 5167996941) (lf 119852807815232) (lf 5167996941) (lf 5167996941)) (node (lf 15638077617) (lf 936836692819181580) (lf 15638077617) (lf 15638077617))) (node (node (lf 1433759) (lf 981883684142137396) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 9150566931048665137180) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8043744303011894837332) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 47830433718291) (lf 954875280517398604) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091735) (lf 7822239241346715402292) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 1103496271203270726) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 936839992696242214) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 819754091852234776) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 918834384642572342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 8191102041038283653128) (lf 7047258149) (lf 7047258149)) (node (lf 3342687) (lf 7305766433879904206896) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9739988966106397196292) (lf 85765799510027) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 819740897981153308) (lf 15637815461) (lf 15637815461)) (node (lf 990906280989769868) (lf 1035944469373550656) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023651) (lf 8560181039900245147660) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 1026920777309929479) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381430800) (lf 8043600165833586163756) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 65427317907527) (lf 9150593986731289870426) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 999887088273571862) (lf 3195149) (lf 3195149))) (node (node (lf 153933305790484) (lf 1117009263874179083) (lf 153933305790484) (lf 153933305790484)) (node (lf 16711622839) (lf 963869282075672628) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 8559919828922833928200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 891820489096872004) (lf 3522875) (lf 3522875))) (node (node (lf 123156108132508) (lf 1035927976698888216) (lf 123156108132508) (lf 123156108132508)) (node (lf 56630151028807) (lf 8486466144289054965814) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 999900281473581064) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309935) (lf 108864000081990) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 7674737351848366751806) (lf 155653)) (node (lf 2617548835) (lf 116553870163992) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 8486511180285328752694) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 7453367386077380771848) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9731907717) (lf 918820095219302428) (lf 9731907717) (lf 9731907717)) (node (lf 15637881009) (lf 8043600157037493141532) (lf 15637881009) (lf 15637881009)) (node (lf 5436465223) (lf 1008926169741606976) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 828744804740546580) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252833928) (lf 9060220986) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450129) (lf 1008900880973905964) (lf 1450129) (lf 1450129)) (node (lf 12618104422856248672278) (lf 9150621011627589025888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 7231871356900223533078) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 1117010363385823243) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 918833285130944564) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321435) (lf 6124985639985762959368) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 909835987118014534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 98965106622475) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 119852807815192) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 125351037042746) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 6051198665889813790732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293082253) (lf 918828891043889196) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 954848888547180572) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 963886874261880904) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130743) (lf 828752501322055700) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 9060286528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 7822338316140471222316) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711868629) (lf 134702523662358) (lf 16711868629) (lf 16711868629)) (node (lf 3424537) (lf 8560181045397803286550) (lf 3424537) (lf 3424537))) (node (node (lf 1279038238836817932) (lf 1117018059967332363) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015575691422) (lf 8486457135990288580660) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520556818512) (lf 7305586267904576503816) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424585) (lf 8191291207615796346916) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630618117) (lf 9060220952) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1008926169741606936) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698520779) (lf 1008926169741606970) (lf 14698520779) (lf 14698520779)) (node (lf 1851562) (lf 720660612170072076) (lf 1851562) (lf 1851562))) (node (node (lf 1187979) (lf 98965106720820) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 8412634117704157593628) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 8265096220299510841420) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 891813891221798932) (lf 2007261) (lf 2007261))) (node (node (lf 99516339626117) (lf 136348770959424) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 8486484153190006341676) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 1103490771497566246) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227941) (lf 891813891624452122) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 810742494416699416) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 954863182198292534) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 936836692550746120) (lf 1876195) (lf 1876195)) (node (lf 3539285) (lf 7674737338654227218470) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 125353386082328) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301387) (lf 954875276826345536) (lf 121510062301387) (lf 121510062301387)) (node (lf 15570960560) (lf 7453250294686092181516) (lf 15570960560) (lf 15570960560))) (node (node (lf 1140957193) (lf 1035926877187244043) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150611967044938924060) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 8486511196778003169364) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 8560226080294565445652) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 1035940071326973963) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 98960878813236) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 5534653800828964536328) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 101166882226224) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 1008905279020367896) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 7896125297933001785398) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425509) (lf 7674611221371986198536) (lf 128108474425509) (lf 128108474425509)) (node (lf 3514795) (lf 8191291214212866113584) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 8560181070686570725444) (lf 155659)) (node (lf 6644097059) (lf 126450682773528) (lf 6644097059) (lf 6644097059)) (node (lf 127008023109831) (lf 4832362554) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 7674737322161552801800) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 981870486713761803) (lf 221195) (lf 221195)) (node (lf 1044936280432230564) (lf 9150404801462079504412) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6375989323) (lf 1035951066443415616) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7305604288900155785236) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 112155286781963) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 918828887084367916) (lf 3557187619) (lf 3557187619)) (node (lf 14430134471) (lf 1103473177297993736) (lf 14430134471) (lf 14430134471)) (node (lf 3293455) (lf 7305703369191469744150) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 1026940571136852058) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 1008905279020531764) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 7305577260705321746440) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 108862389469254) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 136348502523915) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 136347495497752) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077023300) (lf 963882476215304250) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257893) (lf 828743704692031500) (lf 15638257893) (lf 15638257893))) (node (node (lf 6346382602072256233604) (lf 963864887317676076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288703013) (lf 1035913683047809052) (lf 3288703013) (lf 3288703013)) (node (lf 101553310987325458780586000) (lf 1117009263874179144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 828753600833699860) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 116557292929088) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 8412634126500250615852) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034138836) (lf 16443179168) (lf 15034138836) (lf 15034138836)) (node (lf 3195163) (lf 101165808435226) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638235) (lf 1117019160754192486) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028272) (lf 8265123228703135580212) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 828747002958528520) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 9328721944) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1035951066443415576) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 1035951066443415610) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 827469) (lf 7305604284502109274124) (lf 827469) (lf 827469))) (node (node (lf 1695889) (lf 918833285130780683) (lf 1695889) (lf 1695889)) (node (lf 846771849111306380) (lf 8412670146501176623132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 8265123241897275113548) (lf 14430150867) (lf 14430150867)) (node (lf 2015454) (lf 101165002768404) (lf 2015454) (lf 2015454))) (node (node (lf 954848892909928580) (lf 119855827861576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578662) (lf 8486529189186280128556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 134703329247300) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227943) (lf 855774099891798052) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 954857684640038936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8338874188302428700867) (lf 1116992771199549494) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 828752500516749320) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 891813892698193962) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 126453166161944) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 810733699665920028) (lf 12416589991) (lf 12416589991)) (node (lf 121509793849485) (lf 1026932871938015296) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 882806691430170636) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 100059853537291) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 7822230229749414133804) (lf 11745452199) (lf 11745452199)) (node (lf 14832804037) (lf 8265123247394833252438) (lf 14832804037) (lf 14832804037)) (node (lf 3178761) (lf 738678309885607958) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 981901273039798283) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1008905279020417076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 999895885037682736) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 100059450884120) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839618) (lf 9150503894947532996662) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099005867797004452) (lf 7305703361494888349704) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3228009) (lf 936856486981271620) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 8191291226307494019142) (lf 548883)) (node (lf 15235063971) (lf 116553870213144) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575865442438) (lf 123151745286202) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1044962122311188646) (lf 8560199052099731406856) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1269899) (lf 1035913683047514123) (lf 1269899) (lf 1269899)) (node (lf 1044936280432214152) (lf 954848888547131420) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449862223) (lf 1117019159478976576) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 101165808386068) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 123151745237003) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1116987273641459756) (lf 12148170915) (lf 12148170915)) (node (lf 14967038103) (lf 1103496267042521096) (lf 14967038103) (lf 14967038103)) (node (lf 3293461) (lf 101165136986134) (lf 3293461) (lf 3293461))) (node (node (lf 981871590655615114) (lf 1026943869403299936) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356244535) (lf 8043699249423435006004) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 8559955857719852957704) (lf 14967070927) (lf 14967070927)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 85771235328024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1026932871938015256) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 1035940071326974010) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908967) (lf 7453151215494289850380) (lf 1908967) (lf 1908967))) (node (node (lf 253969) (lf 1026915282369413164) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 963856087936204828) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 1008926169741606984) (lf 14027448525) (lf 14027448525)) (node (lf 206716307161192) (lf 7674593213570546450452) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29139004465157) (lf 117653516058635) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 8043735273822407524396) (lf 103916265447573) (lf 103916265447573)) (node (lf 16644833492) (lf 134705073881182) (lf 16644833492) (lf 16644833492)) (node (lf 3326235) (lf 936836693758705690) (lf 3326235) (lf 3326235))) (node (node (lf 103914386186381) (lf 85766202163224) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 8412724202890844700724) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 8191047997842755108872) (lf 15101305041) (lf 15101305041)) (node (lf 3211601) (lf 936849888703545382) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 116557561364504) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 1117019159478976536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 1117019159478976570) (lf 44535388921869) (lf 44535388921869)) (node (lf 201218077605934) (lf 101165808320524) (lf 201218077605934) (lf 201218077605934))) (node (node (lf 1302663) (lf 963869282075574283) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 8412679153700431380508) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 9150593979034708475980) (lf 14698602707) (lf 14698602707)) (node (lf 16510599358) (lf 8560172037099036901396) (lf 16510599358) (lf 16510599358))) (node (node (lf 954862087519248516) (lf 126452897726536) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957927) (lf 819754092523339828) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 16443179118) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 101166211137574) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 1026915279751708696) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 981884780365217846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (node (lf 3539291) (lf 882806693846089776) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 136348770959384) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 8412526031313100505116) (lf 15637880999) (lf 15637880999)) (node (lf 121509793800333) (lf 981901273039798336) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 1044936278015803404) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 954863185621057590) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 819749695013699628) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 882793497961725974) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851398) (lf 1035944471588290644) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 98960878862388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001951) (lf 7231754255613330292744) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391803) (lf 122058140024926) (lf 3391803) (lf 3391803))) (node (node (lf 123705863938193) (lf 954863182198259736) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839556) (lf 8043744286519220420662) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029942616135) (lf 891813890416492552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244399) (lf 936857586492899398) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 136347495432216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 112155286896698) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1044909887723470856) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 810742494416699403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1035913683047759900) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 1008918473160097864) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 936836693356052500) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 136347495383047) (lf 12013723795) (lf 12013723795)) (node (lf 819754100241744018) (lf 981879282807144492) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 135804653068487) (lf 134700913033236) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 9150503893848021368884) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265145767599913156766) (lf 6124994647185017716744) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227975) (lf 7305766427282834440228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 98965375057944) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 1026937269984591896) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500821782538) (lf 1026937269984591930) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16712016101) (lf 666609718046916620) (lf 16712016101) (lf 16712016101))) (node (node (lf 385035) (lf 819754091852234763) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 1035913683047874588) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1035951066443415624) (lf 15101206673) (lf 15101206673)) (node (lf 16712130793) (lf 7231916391796985692180) (lf 16712130793) (lf 16712130793))) (node (node (lf 83418980840614172431630340) (lf 125351036977163) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 8412679162496524402732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224275530) (lf 134702523777060) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 7305676349792728727578) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 1008892084880637976) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 9150611980239078457396) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 101165808287752) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 7305766428382346068006) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 119852807421963) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 7527046286976412385308) (lf 12282355879) (lf 12282355879)) (node (lf 5436448837) (lf 123151745351744) (lf 5436448837) (lf 5436448837)) (node (lf 1900752) (lf 999887087602483212) (lf 1900752) (lf 1900752))) (node (node (lf 1695903) (lf 1008905281637974068) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8412724189696705167388) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8412679184486756958292) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8191246162823429537812) (lf 3227907) (lf 3227907))) (node (node (lf 30238650343447) (lf 963882479503720524) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 8043600170231632674868) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1103509465343000646) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 999890387479543846) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 98959939239960) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 981884780365283382) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 8560036922513145774088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375457) (lf 7674728336952530599984) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760533807327459983364) (lf 85766202163211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 819740898383806492) (lf 12416491657) (lf 12416491657)) (node (lf 990904631520952460) (lf 1117009263874179136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 8560199054298754662412) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 1026920777309929483) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 8412535047308448284716) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 8486529214475047567450) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 1044923084547358742) (lf 3244301) (lf 3244301))) (node (node (lf 153933305790472) (lf 981902375571374166) (lf 153933305790472) (lf 153933305790472)) (node (lf 16711622837) (lf 981883680853590068) (lf 16711622837) (lf 16711622837)) (node (lf 12913153249393756454942) (lf 5534689829625983565832) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211583) (lf 936856485370658884) (lf 3211583) (lf 3211583))) (node (node (lf 1008894837821505680) (lf 1116992771199516696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687899719) (lf 8265123229802647207990) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 1044936277747367944) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342703) (lf 936859785516154954) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 8560181067388035842110) (lf 286725)) (node (lf 2885984291) (lf 119852807700504) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8486529194683838267446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 7674728314962298044424) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 79174032212100) (lf 954848891969896476) (lf 79174032212100) (lf 79174032212100)) (node (lf 15637815433) (lf 8264961085922410414108) (lf 15637815433) (lf 15637815433)) (node (lf 6376005711) (lf 1026940568519524416) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 7305586274501646270484) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 4295442443) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1026915279751823404) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 9150621013826612281444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 1008926169741606923) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 954862082686779444) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321431) (lf 6493920521460625080328) (lf 15101321431) (lf 15101321431)) (node (lf 3375425) (lf 936857584882286662) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 100064618266635) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 123151745351704) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 126450682888250) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361843598311524) (lf 6124985642184786214924) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 112710479126669) (lf 918828891312324652) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 981870486714056732) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 981901273039798344) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 7305649324896429572116) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 9328721984) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 7896125292435443646508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950551) (lf 134701181567012) (lf 16711950551) (lf 16711950551)) (node (lf 3490073) (lf 8560226081394077073430) (lf 3490073) (lf 3490073))) (node (node (lf 156132597465100) (lf 1117018061242564708) (lf 156132597465100) (lf 156132597465100)) (node (lf 175926223028272) (lf 9150539922645040398388) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 7674521149379438624776) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457353) (lf 828755801064947750) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 4295163915) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1026940568519524376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198019) (lf 1026940568519524410) (lf 13893198019) (lf 13893198019)) (node (lf 1654954) (lf 6125012663782550487052) (lf 1654954) (lf 1654954))) (node (node (lf 1187975) (lf 98960341893131) (lf 1187975) (lf 1187975)) (node (lf 846773498580123812) (lf 9150503880653881835548) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 8412670172889455689804) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 909828289731313684) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670533) (lf 112159246352456) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 9150566939844758159404) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 1103509463195516966) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309861) (lf 909828290133966874) (lf 3309861) (lf 3309861))) (node (node (lf 6936696433977169445004) (lf 94561892663320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161600707) (lf 981884780365168694) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 999887087334047752) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 125351036649483) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 6715425576528734748700) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 963882476215304256) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 7674611223571009454092) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 186922681532436) (lf 9150593983432754987092) (lf 186922681532436) (lf 186922681532436)) (node (lf 3514795) (lf 8560289130689348747284) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 1117004865827602443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 918833285130829876) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 5682227753418909384712) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 882802294725836848) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 1026919677798285336) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 8265060179407863906358) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 8560054936911655288840) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539297) (lf 891817192172601406) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 8191291225207982391364) (lf 286731)) (node (lf 11208532131) (lf 136347495383064) (lf 11208532131) (lf 11208532131)) (node (lf 963883583311200390) (lf 112155286831162) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805189808295) (lf 8191246156226359771144) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 1008892084880637963) (lf 352267) (lf 352267)) (node (lf 1044931881714614408) (lf 85766202408988) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449731147) (lf 1117015860944044096) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 738678309751390228) (lf 2007221) (lf 2007221))) (node (node (lf 3422740499) (lf 116557292929082) (lf 3422740499) (lf 3422740499)) (node (lf 3557187603) (lf 954857684640202796) (lf 3557187603) (lf 3557187603)) (node (lf 14430134423) (lf 134702523547656) (lf 14430134423) (lf 14430134423)) (node (lf 3326223) (lf 7674638250666331865110) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 1035947767908483083) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 1026919677798449204) (lf 12684992669) (lf 12684992669)) (node (lf 122610245099727) (lf 7453151213295266594824) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522881) (lf 936859783905542218) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 85763786211335) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 954875276826345496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077023240) (lf 981896874993221690) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835916005) (lf 7010429357724455305228) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7526974222789667537028) (lf 981879286095626284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288702989) (lf 1116978477548437532) (lf 3288702989) (lf 3288702989)) (node (lf 12396576851988690042896) (lf 981902372551442504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 116553870213131) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995733) (lf 8486421102795223040044) (lf 103915996995733) (lf 103915996995733)) (node (lf 136354475983060) (lf 134703329050692) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244315) (lf 882793498230161434) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682651) (lf 774704900767711256) (lf 121506840682651) (lf 121506840682651)) (node (lf 21475369008) (lf 8412697181293080428596) (lf 21475369008) (lf 21475369008)) (node (lf 15101321425) (lf 7231817306008113594376) (lf 15101321425) (lf 15101321425)) (node (lf 3293515) (lf 882806693175001126) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 112159246352408) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1117015860944044056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 1117015860944044090) (lf 1679437) (lf 1679437)) (node (lf 827437) (lf 7453178237092054122508) (lf 827437) (lf 827437))) (node (node (lf 1302667) (lf 918833289358835764) (lf 1302667) (lf 1302667)) (node (lf 846773498580074636) (lf 8486457122796149047324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698586323) (lf 8412697194487219961932) (lf 14698586323) (lf 14698586323)) (node (lf 2015422) (lf 7305793440084505690132) (lf 2015422) (lf 2015422))) (node (node (lf 954862087519248530) (lf 123154362794056) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437512784544503578646) (lf 9150611975841031946284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 134703463465030) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260711) (lf 882795697656070180) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 963864884028997656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 918834384642506806) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 8191093033839028895752) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 936849888971980842) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 136347495104519) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 7527082315773431414812) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301381) (lf 1035940071326974016) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 891813890684928012) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 100064618414134) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 8043591158634331406380) (lf 12819226795) (lf 12819226795)) (node (lf 14832803989) (lf 8412697199984778100822) (lf 14832803989) (lf 14832803989)) (node (lf 3211529) (lf 747685509140365334) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 1008922873824018516) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 1026919677798334516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 6272523563778688778248) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 107764488863812) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 100059853537304) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 8043735279319965663286) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1099004218327990436) (lf 7674638242969750470664) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309929) (lf 1044942878038360132) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 8560226107782356140102) (lf 548899)) (node (lf 11476983971) (lf 119852807749656) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 125351036977210) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 8191291192222633558024) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 1035913685531148316) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 981870486714007580) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 954875276826345544) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 882793497827508244) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 123154631229498) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 918828887084433452) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 1103463281961631756) (lf 16577650887) (lf 16577650887)) (node (lf 3162391) (lf 7305766419586253045782) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 1026943867054456843) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244527) (lf 8265060178308352278580) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 666607519023661064) (lf 14967070879) (lf 14967070879)) (node (lf 3227973) (lf 7305658340891777351716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 94567060045848) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 1117004865827602456) (lf 12148121765) (lf 12148121765)) (node (lf 50033081278531) (lf 1117004865827602490) (lf 50033081278531) (lf 50033081278531)) (node (lf 16712016103) (lf 7674512144379207122956) (lf 16712016103) (lf 16712016103))) (node (node (lf 385041) (lf 1035922479140667403) (lf 385041) (lf 385041)) (node (lf 103915728511147) (lf 981870486714122268) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206735) (lf 1026940568519524424) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161192) (lf 747678909386244116) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 119852807749643) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 8265096202707324796972) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 134705744969832) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 6272640667264605274138) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 85766739034136) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 8486511179185817124916) (lf 5570617411) (lf 5570617411)) (node (lf 15101304993) (lf 738678308946083848) (lf 15101304993) (lf 15101304993)) (node (lf 3244369) (lf 999900283486847014) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 117656804573208) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 6641602571436743295004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996997) (lf 112155286896704) (lf 5167996997) (lf 5167996997)) (node (lf 1648378493358686254) (lf 882793497290637324) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433735) (lf 981883683873701940) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 8265123215508996046876) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 9150611993433217990732) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 882786898207604756) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 136348502523976) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 819754093060210740) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1103490773510832196) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 882796797167697958) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 1035922479140667416) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1008906378532094006) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806341) (lf 7305658325498614562824) (lf 6778806341) (lf 6778806341)) (node (lf 3277151) (lf 891813893100847152) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852209157) (lf 810733703893778460) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637733513) (lf 8486313007608072929308) (lf 15637733513) (lf 15637733513)) (node (lf 990906280989769924) (lf 1008922871206674496) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007251) (lf 7453376395475658784780) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 954863182198259723) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 7527091331768779194412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 8412724223781565628506) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 891800697216483350) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551422750854) (lf 1035944469373550603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 918833285130879028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 7305541231908302716936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440955) (lf 127555698163816) (lf 3440955) (lf 3440955))) (node (node (lf 88521290514576) (lf 1008906378532012056) (lf 88521290514576) (lf 88521290514576)) (node (lf 47833655337027) (lf 8265105215404137693238) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 909828288926007304) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260783) (lf 999907981276201030) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 112155286896664) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 116553870278714) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 5534689831825006821388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000833945388945089052676) (lf 94561892663307) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452195) (lf 1116978477548388380) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 1026932871938015304) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 999887088139354132) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 136348502523962) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1008900880974020652) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 134702523645972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 882787997719232534) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 1035953267681312868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732412989545260630046) (lf 8043735278220454035508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 6493929528659879837704) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 7674728330355460833316) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 100064618266648) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 1035944469373550616) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 1117009263874179130) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040041) (lf 720658413146783756) (lf 2040041) (lf 2040041))) (node (node (lf 385055) (lf 98965106671668) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 1116978477548503068) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322190992) (lf 1117015860944044104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130745) (lf 7305703368091958116372) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516339626131) (lf 136347495432199) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 9150548925446248644652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275482) (lf 1103509463061299236) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 7453250302382673575962) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 1026906483658555416) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 9150620987438333214772) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 882793497022201864) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 7674728331454972461094) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 123154362794008) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 7822194192156302082076) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 125351037042752) (lf 44535388872717) (lf 44535388872717)) (node (lf 1900720) (lf 828753600296828940) (lf 1900720) (lf 1900720))) (node (node (lf 1695919) (lf 1008905281906409524) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 8486511165991677591580) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 8560181044298291658772) (lf 3252619) (lf 3252619))) (node (node (lf 47830836387863) (lf 981896874993221643) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 8264961099116549947444) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 134703462858822) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 1044926383753330726) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 98960341893144) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 1026920777310076982) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778560549) (lf 828755799051681800) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 7674737344151785357360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205138888510980100) (lf 85771235622940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 819740898920677404) (lf 15637880997) (lf 15637880997)) (node (lf 990906280989720716) (lf 981902372551442496) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023603) (lf 909804097925365772) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 9150404810258172526636) (lf 1450159) (lf 1450159)) (node (lf 65427317907479) (lf 9150612001129799385178) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260685) (lf 7305649325995941199894) (lf 3260685) (lf 3260685))) (node (node (lf 153933305774088) (lf 1026938371845161046) (lf 153933305774088) (lf 153933305774088)) (node (lf 136351858475188) (lf 1008905279020466228) (lf 136351858475188) (lf 136351858475188)) (node (lf 12913153249393488019486) (lf 5682263782215928414216) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244351) (lf 999906880153960516) (lf 3244351) (lf 3244351))) (node (node (lf 123156108132496) (lf 4295442456) (lf 123156108132496) (lf 123156108132496)) (node (lf 56630687883331) (lf 8412697182392592056374) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427854647335) (lf 101164197462024) (lf 65427854647335) (lf 65427854647335)) (node (lf 3482023) (lf 1044946176573243466) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 7674737355146901635140) (lf 548869)) (node (lf 2886000675) (lf 123151745237016) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 9150611981338590085174) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 8191237149027105013768) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1138699) (lf 954848888546885643) (lf 1138699) (lf 1138699)) (node (lf 15637880969) (lf 8412535038512355262492) (lf 15637880969) (lf 15637880969)) (node (lf 7449747535) (lf 1035947767908483136) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7674521155976508391444) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 9328656442) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1116987273641410604) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248573974) (lf 1103463281693196296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244303) (lf 7674593214670058078230) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 1008926172627337306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 963869282075738164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162911) (lf 828743704423596040) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408193) (lf 999907979665588294) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 112159246352395) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 125351037042712) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 136347495497786) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 6272559594774731063308) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479093893) (lf 954857688062918700) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 1008892084880932892) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1008922871206674504) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023639) (lf 7674584206371291693076) (lf 2023639) (lf 2023639))) (node (node (lf 29138736029715) (lf 112155286831115) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347742228) (lf 8043699245025388494892) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950549) (lf 134701315784742) (lf 16711950549) (lf 16711950549)) (node (lf 3522841) (lf 738678310154043418) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 21475369022) (lf 8043744285419708792884) (lf 21475369022) (lf 21475369022)) (node (lf 23623114832) (lf 8559964864919107715080) (lf 23623114832) (lf 23623114832)) (node (lf 3162443) (lf 828759099599880230) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 9328656408) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1117012562409111576) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1117012562409111610) (lf 14698537163) (lf 14698537163)) (node (lf 15168258218) (lf 6272586616372495335436) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302673) (lf 98965106786356) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 8043735265026314502172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 9150539935839179931724) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 936849887495585812) (lf 1810621) (lf 1810621))) (node (node (lf 117110136283269) (lf 116557292929096) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 8412724198492798189612) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 134701315375142) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 936849887898239002) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 94562832187416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 1008906378532044854) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1044923083607834632) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 8560181054193896308774) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 125353654517784) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 810733698726395932) (lf 12416508069) (lf 12416508069)) (node (lf 121509793849541) (lf 981896874993221696) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 828759097855049740) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1116991671687872523) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 810742495758942252) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 9150611997831264501844) (lf 14295916741) (lf 14295916741)) (node (lf 3547567) (lf 720660612841160726) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 963886874261880843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 954862082686664756) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 720652915320127496) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 891809493980594224) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 1035926877187244056) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8412634131997808754742) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 828759097586614280) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391845) (lf 891820490707484740) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 8560226106682844512324) (lf 548875)) (node (lf 11476967587) (lf 4832362520) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 116553870213178) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108013067185963206) (lf 8560181037701221892104) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 614411) (lf 1026906486276390940) (lf 614411) (lf 614411)) (node (lf 1044936279761125512) (lf 85766739279900) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6375989319) (lf 1035953265466703936) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 747685509006147604) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 116553870163979) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 981879282807078956) (lf 3959873587) (lf 3959873587)) (node (lf 14967038151) (lf 1103489669972656136) (lf 14967038151) (lf 14967038151)) (node (lf 3195157) (lf 891813891356016662) (lf 3195157) (lf 3195157))) (node (node (lf 711654513434574986) (lf 1117012562409111563) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 103915929829532) (lf 1116991671688036404) (lf 103915929829532) (lf 103915929829532)) (node (lf 14967070935) (lf 7674512142180183867400) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 1044949473497514064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 85770966892568) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 963882476215304216) (lf 12148056227) (lf 12148056227)) (node (lf 12101532530700077006856) (lf 1008918473160097850) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257893) (lf 7231790286609372577804) (lf 15638257893) (lf 15638257893))) (node (node (lf 7527046280383705464964) (lf 1008900883591462956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020201997) (lf 918820090991411228) (lf 3020201997) (lf 3020201997)) (node (lf 12396644407632502292496) (lf 1026938369496236104) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 7305658332095684329492) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029701) (lf 116557561364544) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 9150503889449974857772) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644751572) (lf 134703463268422) (lf 16644751572) (lf 16644751572)) (node (lf 3277083) (lf 891800697484918810) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 819740897712504856) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 8486484157588052852788) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 7305604282303086018568) (lf 15101321377) (lf 15101321377)) (node (lf 3342667) (lf 891813892429758502) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 116557292929048) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1035953265466703896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 1035953265466703930) (lf 44535388921925) (lf 44535388921925)) (node (lf 630829) (lf 693631315811188748) (lf 630829) (lf 630829))) (node (node (lf 1433739) (lf 954862086109429812) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 9150539909450900865052) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 9150566957436944203852) (lf 14295916739) (lf 14295916739)) (node (lf 16510599358) (lf 7453367392674450538516) (lf 16510599358) (lf 16510599358))) (node (node (lf 954862087049461892) (lf 125353386082376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512780695877238806) (lf 9150620983040286703660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 134704134553680) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309863) (lf 891802896910827556) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 981879282806915096) (lf 1302559) (lf 1302559)) (node (lf 42336097181763) (lf 954863182198341686) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859779) (lf 6494001586253917896712) (lf 1859779) (lf 1859779)) (node (lf 3440987) (lf 7674737340853250474026) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 136348502523928) (lf 1368199) (lf 1368199)) (node (lf 15637815463) (lf 8043591149838238384156) (lf 15637815463) (lf 15637815463)) (node (lf 114912724033677) (lf 1117004865827602496) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 909828289194442764) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 918834384642424843) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8264952087519248678956) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 8486484176279750525014) (lf 14295802005) (lf 14295802005)) (node (lf 3227913) (lf 792721505414152214) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 1008922874092453972) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1035926877187293236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 6493884492663606050824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522871) (lf 108864000491590) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 100060390408216) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 8265096208204882935862) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099005867796758692) (lf 8191147077034557440008) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342697) (lf 107764488454212) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8560289158177139441734) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 125351036977176) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 126450682822714) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108013067185733798) (lf 8560226073697495678984) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1663115) (lf 1116978477548142603) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 1008892084880883740) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 963882476215304264) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 891800697082265620) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 125351036928011) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 954857684640268332) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 134702523580428) (lf 14430036119) (lf 14430036119)) (node (lf 3211543) (lf 7305793441184017317910) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 1035951068658057312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244511) (lf 8412634130898297126964) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967038159) (lf 720658412878348296) (lf 14967038159) (lf 14967038159)) (node (lf 3162439) (lf 891813892295540772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 94560952975371) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 981901273039798296) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 981901273039798330) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016101) (lf 8191020978444014092300) (lf 16712016101) (lf 16712016101))) (node (node (lf 647185) (lf 1116987274648551468) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 1008892084880998428) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 1117012562409111624) (lf 15101206733) (lf 15101206733)) (node (lf 25233924214) (lf 7231889370199221420052) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801122309) (lf 123154362794048) (lf 46732801122309) (lf 46732801122309)) (node (lf 103915996881045) (lf 8412670155297269645356) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909905947) (lf 16442982510) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 828753601236353050) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 954848888546885656) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 9150593965840568942644) (lf 6644359235) (lf 6644359235)) (node (lf 15101206689) (lf 747685508200841224) (lf 15101206689) (lf 15101206689)) (node (lf 3293521) (lf 1044936279760633894) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 119852807421959) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 6715389547731715719196) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 116553870278720) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 891800696545394700) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695879) (lf 981883680853491723) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8412697168098940895260) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 9150621000632472748108) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 7453376399873705295892) (lf 3187075) (lf 3187075))) (node (node (lf 30238247673875) (lf 954875276826345483) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091751) (lf 7527091336166825705524) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 1103496271069052996) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 891803996422455334) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 1116987273641295896) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1026920777310011446) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806309) (lf 7674593206973476683784) (lf 6778806309) (lf 6778806309)) (node (lf 3318163) (lf 936849889374634032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 810733698323546123) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589989) (lf 9150395794262824747036) (lf 12416589989) (lf 12416589989)) (node (lf 936861435992506508) (lf 1026937269984591936) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 7674737324360576057356) (lf 2007219) (lf 2007219))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 7822239236948668891180) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 47834326425623) (lf 8486511200076538052698) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 936836693490270230) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 1117009264881107028) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 954862082686713908) (lf 12416639157) (lf 12416639157)) (node (lf 52232909938719) (lf 7674476113383164837896) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506491) (lf 1044939577892864062) (lf 3506491) (lf 3506491))) (node (node (lf 1008894837821505680) (lf 1026920777309929496) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56629748359235) (lf 8412679167994082541622) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 936849886690279432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3285391) (lf 1044943977549987910) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 9059893259) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 116553870278680) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 119852807815226) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 5682263784414951669772) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 94562295316491) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 85766739329052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1035940071326974024) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 1044923084413141012) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 136347495383051) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1026915279751938092) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1103489670777962516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 7674737329858134196246) (lf 3326231) (lf 3326231))) (node (node (lf 156132597514260) (lf 1035953265466703883) (lf 156132597514260) (lf 156132597514260)) (node (lf 12819292335) (lf 8265096207105371308084) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818512) (lf 828744803935240200) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293511) (lf 7674737337554715590692) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 9060171800) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 1117009263874179096) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 1008923970718318650) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 7305586270103599759372) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 98959939239947) (lf 647199) (lf 647199)) (node (lf 103915728511141) (lf 8043699236229295472668) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1035953265466703944) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 7674638249566820237332) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108525670547) (lf 136348502523968) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 8265123224305089069100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224209946) (lf 134701181157412) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 8560054946807259938842) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 1035913683047514136) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 100059853570102) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 891800696276959240) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 8560172046994641551398) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 123151744958475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 8043555121041219354652) (lf 15503646887) (lf 15503646887)) (node (lf 5436448781) (lf 126450682888256) (lf 5436448781) (lf 5436448781)) (node (lf 15570960560) (lf 7305658327697637818380) (lf 15570960560) (lf 15570960560))) (node (node (lf 7600842271574581133446) (lf 1026919677798285323) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 9150593952646429409308) (lf 4228243495) (lf 4228243495)) (node (lf 186922681647172) (lf 9150566961834990714964) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260675) (lf 7674755343157132083220) (lf 3260675) (lf 3260675))) (node (node (lf 47832447000599) (lf 1026932871938015243) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 8412535051706494795828) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 134705744560232) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 891806195445710890) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 918833285130780696) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 1116992771199664182) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 7305676339897124077576) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440993) (lf 8191246178216592326704) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205143286557491204) (lf 85770967253020) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 7527091322972686172188) (lf 15637717129) (lf 15637717129)) (node (lf 1695823) (lf 1008923970718318656) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 720658413683654676) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1035927976698888203) (lf 14027071633) (lf 14027071633)) (node (lf 1450157) (lf 94562832302124) (lf 1450157) (lf 1450157)) (node (lf 65426780905495) (lf 9150621008329054142554) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 7674584207470803320854) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1026919677798383668) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 720657313366704136) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277119) (lf 1044942876427747396) (lf 3277119) (lf 3277119))) (node (node (lf 123156108116112) (lf 4832313368) (lf 123156108116112) (lf 123156108116112)) (node (lf 98530627489893313900199942) (lf 9150566945342316298294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 7305766411889671651336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359091) (lf 111063023337546) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p30189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f62e78032a21703a488541c780da077c0b741c5838e1b1c0e2517b809603bc821504b8b62412a3d8c7b1095d45e6011802f081d1dfe2ba81670e3a1df63be839c8aeb15d43bf839ca18b078c2d781f68f0316dc0fc441580e210523bec7d70f011d2e16f81d306fe43141ce874b100e1df23d7c7830f5d1ca640b8728a25f0b4c07290c5054a44ba8bbc09303d245ba8bac1df01bd45ce319865ca073014481c424f80ce093a384c4990cc1030638480c0a2e3040424b80dea2df04048b6c49901bd45ae880809e8e231fdc3885169883e12b28aec07122b942ce3cb86ea8e0703048598702a2cf0bf406f5165833207d2871d0e30181458e16c90c4a2c31e643d4c8190f51457e04a82e501bd457628b8170a2af0c0406f50e5889a12b23cdc0c121ca058a383c0c10e061c1c40b88070dd61e6c8ab83fea2b701bc17380dea2b31094255515383a6022c8a95157800e01f28aac34721a1454e08583472221454601b809e8e170304385914f8fae1fe432a514d81d212248a0514b80c6107c200511585b244528a4c4b901bd1c3638680c0a28f030438188170dd601f28a2c4ef0a65450e37787b4a283108487ec06321f944fe38180c0a27b0a8417b50c7a18e093a3bfc77f0181200640d88010cdd44be04d874fa25e1d3a89dc063227502060318080a27700ec03c50ef80c64262868c06321de1f5c3a7824d0022001486850ef80c61bcc38e90eea1c7438c129477f8e121fdc3bf50d5802e030486a86d88f2b201c3ca47a18f061e82880d10101811c1638280c0a1af0dfc06090d7030944e689683aca26f018c071809b00f644d637786faa26713142b6853c8ee7206c3b951318f721e0c380512f8fae1bfa896c80d0f11426e26187ca8dcb1b943e0506da0da16823e6c81b0f991dc684d8770901b203c406512b8e1603023dec81b0f7944a61848322a24f0e0c852c3a5214a1dc2892d0bb0641448e25b8660a2430c24190511f8ece1e3c40a9024a23b1d9c3c788150d6d1dbe078876e8e1f1c3c40c86eca237202435a474781de1d1a88cc1ef01bd445e10385fb04a9445606090e32189444e403874a8ddf201c377510b80ce442a888c065018243940b3510f903a1dc236ec74b0dba1fce3f98650a21b0c84875d0bb0d691be687586f88ea71d4c875d0eb05ed442e01c8078a2130c2485ed0bd0d69441e40c86f8a20b18f432e510390321d4a871d0e30e9543de03390f6a2031c0c40b86f6a1bf039415482f68e8f024402580aa8dc3012c02681ca8daf1d1c3a786d70dc21bac3cf90dea1ff1c1c06050fd81821c0c38386d70dba1bac3cd90dfa1be01f287dc8070f3543e63ae82f6a1ef081c12750f5876613ec20250f381fe16dc0fe50f181821c0c36b875905ed43be03c800302c143b637c90eb90321d6a874c09721cf125406f50e1a1c2030238cc8070e31439638c90e3900e1c1a870c70920aa05823aec6e10eb9437e0038400a1bb09a432e476f812206dc3b74715902e1c5284cc07901824264375472f8fee1cba866d0cd0e8d436e0e88160a1b3205c3a3472b90321caa3cbc8170f2d435e39590d590321c120c9c0930325434e088816e8e371c6c3fb874ca1a3058403c90cf8e2a433640b86eaa1972064387408580960212864c6e10e9d431e3a780c10dc21c2a862c20704990bd617a80c10eb2426640b87028edf014c05541978126065a373c6e70edd424e84987708f9713843e086b70dcb1b9440946e9a1321ba43b887cb21870e0c336853ca183029423e50bf8d22188435950b78306067a838c7c106121b943b283228dc71acc838880d0dc61e2485b507da0fa1dc285ec3232177202c3b0c81b0ec142e640586b6a16f128433090b585e20e92859c6d70f6212b2858c4c109c142be1c586c8a15b1a5c1fd8500a157049419150a98d0e18f436050a78cda0c8a852c6e90f09428e3df84e0a14315ac2d0909f8fc21b943c583a6a13b130c29e509b8dd242663c283a6a12f0e9c1a690958f0a1da640e87688ec71d8c1d386e30f11424e40e875ea1230c1c191508f8ab21b22846c15f0699200e401866ea11712e433050898e721efe40787bea10f1f2c40e8734a10b1a7436647258dca1c92841c7bb210320743e5507f8f9641f640e8808a0f714f433787cf101e200a83cc5010f761f1640e87c4a0ef1ce483ac80f0ec5140e34d815f0a0541ce176829ea0e31acc837c59f20db203440787de8bd31a242f4506b8982137a834c01d005e0fb2833c20f05720a7a832c51d0a32048a831c55f03f140fe1e1903ea0c304440a4505f85ee41763a388170eb1416e06580db03ed4166038840f0d56103282bc79d20ab1fdc38d4607881e180e30186070d09034606880d70065414e10882130d094146038849b0819413e35f8532810b01ac07f8084a09b157c23c504b893241260f1859aa08f1204257504581ee410e0358084a083157c23e41ff818a034c0fd41f983fe031c0fc503f812e126c2255037812e0ef481b503d892e40ee03883bb081d40e603580fb010940de2308495089540d624b840ca067159c818c38d0d9140be2b386c8a05b085414f47e790361f9a815c55f0d9140a634986b6a04f04840c850258d2a1ada811c4cf09a200ca810c6b70cce0c8280fc30f07260e0280ec21505d6098a80dc56d098a14ea80cc3fb0855) (ReplayFast.packedGroup 6 0xc8a68cc14509e1267e2e385c50065263633386b692eb12842cf496389be0f3423e84a10b4d246634486c891ff0bec8ab48b5a25a0e9a0f9c1f303e2037a0d1c1350345224e45a88ff0eee1f4448c896311252466045808f0aca156c48c48ff91fe022c04692350d9924664c6922b12e922d647f808b011a22d444989190d9a0e441c2877712c71cec4d448e3a21e1cd245ac91911fe022c0478089011a238c4cf864b0c9a258c45a838d01521b2c36686c91a3215ac1c88443070a26343bb923b8fa214fa471d23b12ea022c047808d0d121b241c5838d11c622d4184864f070e258c3bb85c30fa219049158443131948ee47f868b0d920e3445a864f0c9a258c4cf83e30b8617b436692398c86419e1769066a46f170c2f5523587220e1448c523386120e1a4d4c08b0112068247fc69d13521aa434788fea46344cc91787ce91ff23fc48c808b011a0c3c1c38775245f203435b522d893212ec06f522b89861502914c6a70da51e7e033879f21f6432487f800d049d489e04880f101bd48962ac8550a4470eec206522180ae02b21cec37f0739472e07f91caa43f441c3cc4e6981d6038c0748e68a43b0ecc210921b880242cc03e520f893e077428c920f0a8e07cc2cd521983c603fc8b6505780ca13ec3ff905702cd485e38a86f6a42b172432052139cfa17ec73a404b809602b22c6c58d09a6152a908c1e50232063a907c547204d48362f98650a417047c0c7520983ae0d1c0b0520789a615542c0854aa3670eec28e91b2a40b039c021845d013d43e607290f90e3906ee0dd81b90d91480e0ef81fca40316d4364517d8ba245f28ffc5f1082546f628b91bca3fb06fc0de86c8a3f7159436451f98d521b2a8fbc7a107fd435e04682db21ad440e1c583388533440c14c51f58abe11d2866d0cd049d47ce23881bf015947c624b840ea3df1fbc3e7853aa3db162436551eb898614ea8f4c2032276479e866824ca3cb19e436051e386220ce28f0c49f08293ffe2438ffea3bf1bac24287e2a3bb0eec28b9034a3b71a9c2c286cea3b300dc212845d00f644d689a809ca3af170c2f451d58bf61b7487b517580da45d28e9c0d903e94746226809ca39f0b7487f51cd81ba12f28e5c5b103f547260f783a2a38f158c36451c5871a0b2a8e1c2e903de45ba89bc205052e44dc11551c18b92191a8dfc3af07fd46f60b8802f081946ee1d786d8a3730da41b08684a36f0b4c2fa8650a36b170c32351b3893e10328d8c309070146be22e809ca35b125c25e51ab8eee1f4429d51a981ea070c23880aca34f143c20651a587760fb28d1c03107dd468600383fea33f13ec0b3519d805a09128cdc7d70ca546662898172802f04e43888016a32f0eec20a5195868644428c9c24d23230d0c1d1518f8dde01f28c6c5e70521462e346868706f91ec63f187b0a3131a9c36542c380aa03c41619187837a02aa8c2d1630e36436a3a9c2d10ea5460e2f383f0a3031bbc04051718dde01e28b5c5e722d30eec1f85159a1f21bca867d0cf00f1454e2af81faa2a30f041df8684a29b1a9c8a5c5850d9544fe16882a3040a1d4e3a98296a26f1d0c3aa512f81fe12f288bc0e50df2026a87ac51708190dce889824c86d70dac33e83728eff076c3bf50e3811244ba863c08922d5418e03390c6903b019c871460780e2181a40dc04d208520660769168902f023c8a646d780d21b5a3a5c0670e95203e0759158900f124c2bf480585be454a401c069222d1ffe24590f48ffb022489b47fb8ace418a3fcc07122e11fde241914a8fe302248a8407d80c601f203cc06300f101fe031807e80f7018c03d418581160612126c0670499027e044809e852f023414b41878116061a0c5c08b0315100603484008137022404d4439811e10e21ffc06907fd10160348404880701a4201418981160622128c06704a10956033825484a7019c129416780ca059a0b1c06502c50596032816482c301940b04437811e10da21dc08f08750276044809c8533023414c443d811e10f23f7c80f10051f2640787c88f47203c3d1476d901e1db2391c80f0e451d5e40d87568e6f206c39b46db900e1b6a3f5c8070fd51d0e40387428fc7205c89f46d5902e1b523d3c8170fe11e3e40b87a68f1b1e3c3c647798f1e1de23b3c78f0ecd1cf63c7873c8e4f1e3c39347e18fc61f823e8c7e30fa11f063f187c08e771f8c39d47e98ffa1fa23d2c7fd0f491b7e40e86de877320741dc47838f061fea3f6c7830fdd1f663c187d88f731e0c3dc47d78fae1fe23eac7d70fd91d163eb87448f271fdc3ea46d990321b623c8c8190f251d0640c87408cdf201433746df8ffe19ba1dcc7910771005e36f80168db71b6c00b46d98db2005a36ac6d5002d458e0339162a1b7042c03290daa0e702548395067812a419a81ac0712069112e04b844a815f024405745eb8d1217aa19ec68d06790cfe346833e84c701bc131429f812a0a7a816c0952059103e038840e82df01b40b7417380da05ca0bac06d02e902b604880ac81570244055417180da05c22f7c6890bdd17b634485ec89e31a2c278433b8d1a0cea1a0c68d06810ce634683388d831a1c36050278126409a0c8c0930321063e049818e832b024c0ca441180e21042209c07108251036038840ca0a30f0c828517f80a2411280ec06f2039434e0ef806d21a5)) (q (ReplayFast.packedGroup 6 0x435420f84251d994356038806b1b16105c6c4415782b6055c86a534d883e10947f3521fa43e02729a5c69d0d814d2620f841d1c314d1e09884e4a11f01b4847806b1b754c96011801902960e2c0a7508f9d2605dc77848e184aa1c6c0b3489191c240bc4484f9181ae031484784bc92db05dc788492b86f223b247ec06b1b89233e0698885818a07f20e6c38d03990a3614680d3018a1a7499a86bf03fa0de4038806f00d636dc6e38dbf0bee22149a288fc910b1a7499a86bf06f2034c06281fd051a01ac44280711b7e371c0378db70bee01b46cb837b02be185c9a4852312fd221603580711b7e371c0378db70bee185c434428da66a0de435f837b00de01ac442885d108620f41468838910b4cd435f837b06f23e444678885129a23b49a388c691e71d8419148cf80de01ac467896d11e624ac146c5a5060e1f743f287610f1a0c841d6821d05e20a327aece850bee3a22442d33506f63e4406980c50d3a1afc0fe83790a564d149a480d7018a01c40379325097a3d740118019029e034c038806d0842109c77a8f871d2e3de42c78177110a11bc0cb81c4a64b01c403793251f0a17dc7c75349932e21a447088fd12e64d1e18381310b4a0c8c9a1d0750fbd3e4606980c50d3a4cd435f81fd06f201c4036852326864d149a38f9110d223f44bf815f1df6108477a4f91a68e035c06284bd2692034c06281fd00e201bc7aecf5d1f1217ec7c8534981a603140fe80710c3e108421393491ef213bc1f18e9702ee218a9a4c42100e201b477a534781a603140fe807100de01b442488ed1292254c0af8eed1df617dc77a534580e201bc30b534381a603140fe806d1f1e4d0c42488ed1292057c77b534381a603140fe807108423e12387c1390e1e01e29a0d33710c540be1c5902e907f20e4890883ea67f21d4442533d8ab61b2299dc0711edd4ce6434884907f6215299bc07100de170430a53358d3a42a2999c13121614cc6378879d083e0ffc003807aa65f0b4c3cf532d85a6418a36bc6d7049d425684a83a6a657080c994c2e1049d4c9e255918fa31e1ed2992cf57083e3d62991c5c90c1d4c86234931f877a112a98ec1090336061a3aac6a90d990a5e36d8755052d4c6e16b80e521fd151e2a38196a63310e43d6c6510fae1eb298bc1d10216059a98ac06503b244aa989c3c90d094c462a4903ea61f0b6412a530d83ae059a985c6dd049d4c2645a86b8a60f06c40a951ab8b92199c33292150c8610c414a91ab070128ee9838a3b137a04c45654a3b825604d451d530793ca29cc0968ba0910b20bc4278135107121d6983887502622212983c12d0256233a83dc30f030641ea982c53d210f421c0d053038d4a1b2a980c6910d654bfe26592fd8d5e1a1297dc6650cce4b1a97cc4d30a96495c28f52f7888611ea928c5eb0bd2017492852f5871a02a416452f3812e02548e04fef9fde37f420d8ff8a5e337447d6841b1f5d4bbe11a8340a19b433403e52ed812e024482652eb825a42c2974c39125cf1a9436652e58eea0e0a971c2d90fc54b3e2af92cea5c3159c23c49618c9e258296fc097012a46d296ec23d0bd54b6e4058761225122ce45988a4a5b304c496b48b3812e025445952d7a23a0c8a459c64b236a22ca96ac239058d4b4e183812b0645447e88f9128a5a315540fb52cf812e024425b847892c3025c04a864d12c14b3626184e0a57f025c0498557257d423634d908ca5971d943e090b0a593130c09892c789c24b1619192c38ece1f0a960c091012a0b2295fc4cd0aa14af6048809505954876244921c92c346d44b052bb812e025432246e78d2a0d3435b86e710294ae634a830f0726425a95bc057015d0abe3b082af064d085e10b82190d090b4604682d12255494e929838d01594ad624483b3080a45868b0843c8dab019c10186d4a56712341d985fb08094ac6085879aa55f0b7c0ed90fea55b03946b352ab840608a2954c0f3056e02ba953c1e7031d4a9607e81e101bd4a8e07e92a183c6037a94fcec7084a3b02159c2e505664a76107829ea5373dbc7ea8fe525330784943529782160744032870521fe444436c911307fa0952810c3a70f0e1e243b0880d20414a560279042a527114c2278e2ea52307848a681fca51f22d4812528d81fe03c471a4eb585a60b5c75a514b868619f48a5528b806e114c04e528980b2053a8a5c1e10746452c06481fc830b07440858184a50f0ba41d1528580f64a0e8a184aca3a345c437d51cb81c600dc8e585b1097a06648e85281812a0bb406f527f823e065a93ec6d90dd949ee3c383a68f3701943cd527980ba00ca93bc6ad0d0949d624885f308011be615486f9013d49ce28b81e5023205d2938c50f24df127c20952578936495a936c1e724d70bb41d152698a420fb2933d0750f1107362b380a90399499611a8338a4c71574364526189a615320a9c113031d05360a9801d0299497e39b87dca4bb0f3426f525b8f9a1f742d052598d0e1b2292bc3c3081d495605482cc87e708e492743eb87d600841f9525381ea02ba928c3bd07d9493e31b9236a49b1334278524b87c613c2924c6af0a3d491e188833ca48b0f8c2f652438eea41d489452418f7e1dd291fc5c30c8148f62ac84430a9548d63ee859ea147022c047922b0986428c3e751578fba1f7c3de880d09c2199435b498d931a) (ReplayFast.packedGroup 6 0x9c00c868b0d120fc20d8c1b100d6236c1da85ad0b6e37123d1c4ef0f450ed646d83b500d6009c00c91451a26385420b89931c0d344e1da81b111b645142d78d13082e009c00c899300d636f26f1c02300321a34345814e9a2706c42d483b511b6451498c80d500de01ac0308023003200946898dd71bee385c35f934109de38143648333029206641c6937303820a7c1a18d771bc6010c14190e31bd94d060358d130b52347a98cc06b004e006420e8419132638128a2c8db00d601c40d88e0d0b5e36fa46dc1b100e2236c212841b228a01c42d685b71f0d451680985af1f09236e1da88db0361447688e9128a01b3dc420f8f6ea0133de420f8f7a932713bc4c948af915e403268fd3250d91265e013801913271e8c1f648db804e008c00c88db09de0fc41f6814f02961a2481748db80e2236c20f90090b5e3de246dc8db201a16bc7bd48db8b5a22be2db8f7c83630ed40d893551332347c76a89970c421a44359880b0fce4c6420d88af0a66233c9d548af93321884299868b09da451401180190d9218e4199899311b605242de88af0bbd45168a28eb0a63306c49aa89991daa265c31086910d66204c392817d10b93b5631993449d6f37ec20c8df09a3f347c1da8edb1d6e0ed4276868b036201c476a89930c723ad276aced521f3233c99d4ed580e23ad4011801904fa1b241998ed511b60524457c225071a22ba76dc07127092686405876121210ed676d83b513413b960fe8e969db70ed40388edb0b5e3a5a74cc07100d6362c2148edd272e43526c8c46f24a61b221dac3b5083e10846c88ee31dca16b47544d91876a106c6c88e990eb61d3a74cc41f1d3136461da841f1b213b8601380191d9f18bc1f84e9b804e00641f7862b267136466c88ee10b6e3a726c8c5ad0b5e3a6a1dac06b1b2201ac76785af1afd0d26035806f1b060b4c105c2831b09082610582090dbd0d162fd82e121fe43ec2028013076e0ed48888349068a3e2e35986df10113cb637286b29d9f01ac4678d7e836316740d8938726aa3b3a794c4191c093b3e2d287df101a1c8c0be8ec590de1adc85f86b90d1e21a430d862326813ab62e085ea933b1884311899c9cab0874037806b05111e8e0118019029e052c087c68d205d043616980610e0a44ac99686d9219217f42fc810d021e093436f815710121acc43741b1a70e3b143d18ead1d9e3ca420d803b26aa14cc276868b228a01bc036802300323d3432c86c9119e0ccc7c08f551eca3bcc0a4849105c2080c07481c126e606c472a83431e5a022494b4f4d919e3dea794c0711e52233c7c24f29a6aa14cc276868b0a6213cc038806f00da008c00c86590d92233c1998f8b1dea3d5c7b3814905c207049b981b11cae0d0c79782a921f24c5a767cec51d5a3b3c20d827d1dab01c44678f4e9d9f1e8c9aa91451d9e233c7a64ecf9d8a09f47564ecb85be455275bc42708423b2a756c7a31d5a3adc2138ecba6aa01c49c94ebb919e3de275bc0711d6b233c7c44ead883610847568eb1919e3dfa756c7a326aa45123d1c7a313421084754c8cf1d3d3a9e3b08326934301c430bc8cf1d2d184e30b86790c251e8e762938726aa3a9c754861b275218e44d0859f0fbe1e8c2ee842a9d5301c49cf4ea7a70e106c3ad874f1d313a8613e8ea69d33034c06281fd1d353a061418ebe9a3f4d54299475b804e0064345868907e2347a3a7c0d7018a12f4740806f1d5a3b542fd82e1092211343a793191d9d1d3e0378ead0cb23aec0748ed505c2113406a802508c611943648e2f0eb60a7c75b82a521ee1d3c3f84e81889a1964230846f08da1b2474088cf1d311d6e06980c505420e340fd8e9101d20b4c17b875b220e1fc47104e8181a60314037806d00c2008c7548e811d6238940748eb5091200dc75082a1071a431c0c781fb03a23ca2750c0d5004a0a7c3224e999d424dec74c4ec5a70e035c062807100de4eb47638ec31d5612f420d844d1d8211847628ecb26f712249bd53ad919e4d5499d841b0a664eae2778f6ca75341bc35c4fed9fda109c20d8ff69fdb3f9c2108feca74f3fcc9d2c41b1fd5460e013801923054cbe99793a3801e10129d0c1c101554c1e0699306a73f09f4752539d831e4e6e797819b1cad4e6635c86e520d54e5e0138019272b18e41f7538ba6aa14c29c3d387084a4dac9aa807127164e4e46791451ef14e2e9b593872716233c9c8c07100da3bd40bb8e96a71f15649ba524b8996158c925538d888619029c5d38708524d549be886ea71315249ba538780e24dac9c2c06b2707034c06281fd1b7d4e06101932ca6d74dac20f937f919e4d5a9a2c6a526894df683686b8a6f70b842fd931987664c629bcc3b3086d4dde0e892b0a6eb034c0118196a6e70ccc1be536ba6d612849b8c2830cc14b6e96d86b8a6df359c0cd8da8a6d7107c9b5536d81a603140fe908ea6d701ac06980c503fa36ea9b4c06b0112023c4138d7108d237d29b3c81f0f354d96035806d1b3e07446d58dbb035607fa6fec2e11bf94d8e9a68df2a6ab18f49aa53618ec644a29afc07100d637cc20e8dfaa6bb01c40358d93083a362a9adc3792695486e00a800524354d66038806d00d6369c20e8da2a6af01c40358dc7083a36fa9aac28d26a7128432d5351807a01ec1ec87910dd93c5e2128f16a69f01ac6f850d580e2))) (q (q (ReplayFast.packedGroup 6 0x1c446790088a9f01c4105810d1d7601c4105810d0b6e3de219ac61b0c42188c43488630b8217a2086c20b00e2106c20f874f021a1e8c9d3410d8e9e185c03b8421083e106c0d8848f041601bc036854f1e323ef4768900f03b213ec35f8335105209f4141810c8a9f1d3c25b854e8e9f108420f841b041606c42b589970e9e3ac43adc6bf0eb614c24cbc8cf1ed9185e210841f083606c4247820b00e201bc03580610c2e076427d8997274e3fb47d686591fde3f4c2fd80e9265e000a4cbc1b10416106c20f84210a9e185c27d856b10aa265c25b8ed1066a403a4cbc74f10aa01c4037875b1f7e184c8a290108eb7378c038806d0d7e14cc27484ed0a3e1b2435793728e9f1d6c768874f1da525a62bc87d90e3d185e0368f1b00da01bc7818f1d0bf618cc434454f8a9e185c4b48633267125a6105841b083e153c30b89690d7e14c403689971e3216dc7794d1f868620724cbc0770c2e153c4b486bf0a62108420f841b0362123c105806f03b213ec414898104fa0a0c4cb8fbd021b3e747ed82030219265e03780610b6e3d541a28f8092d3107c20d820b01ae031403893a7097a1e8e2db8f6c8c2f153c20f841b0416185c3ad8ed10e9e16dc74a46178a9e107c20d820b0c2e3d3419ac41f0836082c0378fbd1fd613cc01180190a42052c0a783351f3a080c7bd81b1083e106c105806d1e3207647f586bf00de3ef424781a7036e0a0c7a48e691fb6022c086c10d07ee4cb230bcde301ae031425e85b30a42347a2a7c421083e106c10580d7018a403c25e85b71efd082e0d880d7018a009c00c854f0c2e082c1f684ef0f4625a420f84211dc612f42db8e9e92d301ac013801907da13bc1f780d7018a01bc0368d7b1b064d746c984fb1b1e17dc25e92690a4e25fc99b85c10d5a17ac11e837c8f47009c00c939504171e8c105434980da01ac0ec8d968417185c105834912d2265c21084b71dc5265e035899692d3082c1a4806b12d2265e25b8d8e92d3153c35f81b10c2e082c1a4899709f60764247806f050625a46c2846f08d23acc75f8edf011e0ecc0864d859c6a16dc7104969889a265c0ec828312d216dc13e8e9101c600dc03780611d1e344c746496992d23afa4cbc06d1d0e16dc73f4349841601ac30b83b5079a06c4036834909f635ec74384210e9e3a221a4c20b0362185c247854f076a0f34037806d0692108475486bf0e9e3a1c75981d9132e38d42348edf07660a0c75f808f021b0b4c074842100c2000c87f807521f604342028011049244424cbc3b5079a1d3c2268e8112d3038c01b806f1d6601846898ea08f331e643d4c7a908710d26035844d091e01bc03680611b1e35ec6c1899708c211bc0ec8d8d1ac20ecc1a48d930bee1ffc3cc87a9086e14d429c93751af90d26035806f1b06018432c8d951b0a4acc87d931a841706c430b848f0a9e01ac20f841d1b2625a41f1820b0b3a413a105c06b132e0d240368d7b03b2113403087b101da082a4cbc089011e35842348d8c92d3185c20f854f083a01ac0d8806d1af613ec013801907e201ac6c986bf1afe233c2908855130205f439388150d71185e2a781b101a60314038861712d23b644cb859d1dc9265e038806b1b1610a476e8dfb0d7e01b474281d9090a03ac0378eaf00c2009c00c8e83132e43fc386874322261ee475183ef089a12ba751c5d30bce3a9401d8203045a3a66126831d06860df2741c0711d2e14d4038806b1b1610a476e8dfb0d7e01b474281d9090a03ac1da856b01a603140308e830e1a1f642bc84f30a5e14c42ae84e70a9a3a648158e8b835607d2741c0c500e20064044808f011638c476b8e8b035211a40564dfb80de01c475782d305063af24cbc0d700e202240478e3126423b5a372c6e50d712356038806d0cfe19e428f46178c2e23544b4c4ef132d235603885b71d2d185e03880d7018a12f43d186168a9f0ed41e681b100e2009c00c939f27424ebc1f683f108c237ec7618ea300d601c47f8856b00de3d0c2a7853912d218e4147821d047a139446a8e558f861d9c1934dfba7424ebc9cf806b03623a0c6c3806b004e00641f684611bea11341da8eb91bf6460c32c8e551b953ae61d9806b00da367c0378dd1091e01842fb87ff0f321ea421b85391b563a8e98386c89d07009c00c93af07da1e8c21093a1004e00649d783ed08de11340d8806f00da01847418eab1c563b240ec803701c6460c7518d131d714ebe9d084ef1d264eb62db88ce9d73196475c53a180e201ac9d084ef2757361c761841f1d8d4e869d089971d8d4e869d5806b083e4e829d5c07127594e7e03884eb27564e7c9d6c9971d854eae03584eb2743265c6c3539f804e006427583ed0ab24dd4233856708da1b1c0d8856b00e201b4011841f08423b1c7888ffb1e8e40040a884fb0a72460c19c897b272f1a0c33e851ea7271b9426f400381d20b4c3f1879b0dd6000c03c53859ab210946aa51d1804600641c4838d029143de10390629f2b0b6487b4e5f81d201c40378f951cbe00ec15491d10fe14dee14a901ea2ab075c8aa53418046006419981b902914c662af83eca28b17ec4344dc9855243c2689c2d304060aa46894d6d818a00649d04d13a18e027c1fc86fb2226093a46dc0d500d60094150829f11b635a41518d6c93271a54875909091b70a941548dc8876b) (ReplayFast.packedGroup 6 0x3f7480182d301d245526d0c07100da3c7c2148f229b270f3c0d880711b264eb46ca4d93879e043409280d3018a1afc6c9904f03ee35b629885651ad9364e0d88071021a0f3c9d68d9302ee4e1406980c50b6a1b240fa8d85071a410441a864f1099364e038806d1e2e3c7a413cd930506209a6cacd95084a109c80a4d95a00e10a48054d938506233c2da8d9300e2035406980c500da009446781f50b6e1b241c6829f04ee36842148f1f1f3e39dc6ca8fce9b4301c40368f231f423f4473c8d9582ee0a9c41a4d938506209c6c24d8f81a603142b391529b0b034c06291fd03e9209e03883b51ab61d6e2138d54879f06c408680711ede209c7b383cf1b260b046c78d8500e234bc06b80c508523e143ad84bc9b1f01c46c74d9380e2031400c80af1b1f363c6c2c2831f110f3e038806d1dea041c0378f57024a4e4401c8061004e006472b808901c6364c6c286fb013a113413b8f4f2276080c37686d921960f3c09c8f7909ba0fb26c2c0711cae038c09293911b09364e03881992736008c069818e904f04340388f6f0362034c011882703324e7408681b100e23dbc4138199024a4e440378f5722161bcc3ae82d301d2031400c913d0155363e21484271f0a11bc7bc482780e201b477a8107024a4e440378f5722161bac37687412196441c0748039027213746c78f851b263de421383d307a23e2404e8e5704fa3d3c36a808f104e11947c14d9380e2009c00c83ed089a11bc04e8e569b1f01bc0388f5701aa009c00c80250942109421490091f12460c1f88f4f0ba6080c11582a105460a7c7af4d8d89ba04e26c5c4eb07d936269c786c89b0b00e48b8475b8b661b220d8c07100d604346f981b10eb636fa6c0c4b724a520a60628019057602aa3d8c08d040e1b623adc8cf00d601c40368da30b3a16dc2d78e0b1c1a07643ad87b1105226046c08deb0506383c311862112fa25fc13b8eac9b0301ac038806d1b460764242806f1baa018416980ed0e1a15f63ec857c8f6301c403585b700da368c2d78e0d03b21d6c70584851b0215840378dd5018a14846c28daf0f62342c1418deb01da20146c447b180d601c4688802700320fb481786c906fa0d0c3d84d89a52237fa6c2c06b00e234440d586c89b03034c06281f49aeb00fc0cd8138910b034c01181ab031d082e01380190aba4c620d8c06b00e2082c7058edb00da368c68881b102be05746df85b50b5e383424286c90f6301bc038806b1baa035406980c500c200940fa81bd071a35d414f808901ce44546ef475b80d601c470585af1c1a12142da806f1baa344406a80d3018a01840138019004a1afc2938d0b07da1b2422681f5033206f41c68d75053e022401f80e7013a377c15ed2e30ded06c603580710416382c76d859d00de37540368da301aa034c0628061004a207c3ad85b50b5e38340ec8485110a149c0d882bd089a07d40de838d1aea0a7c0738ddf05b21ec2442c06f00e201ac6ea806d1b4637cc68880d501a6031401286c903ea0e2c1c681ab06fa0a7c6d78343230a377a3adc06b00e236fa15ec06b00e2344481581b084173b6c03580710b6e36fa0d8c84f00e201ac0138019109a0fb41e98e0082af19fc278410d80e201ac0d8820b021a055c44282bd270601ac3ad88cf1b791d6e3ad806b0832233c6e3475b81ae031425e856b0d7e1d6c6bfc5330a6235f62b18d6d899613c215ec885021a082c0d8807100de01b40358061003234346c38df31ba2367c6f8848f1d6e076427d83af0cb237f47f78de70bf610143d08d831ae246a43648d6d23aa0af46ee4885841604344428d7780e201ac6b9cdbd1b86105c6df4d0b80e201ac4cb8e011c16108c70749979162382420b8e16910b034c0ab8884914f105c6eb47a39aee105c6b9454f9bd2105c6f64157821a082c0d8807100d6153c6c087a31a16055c6df89971b15055e68587a300d6055c6c489971b79055e0358419114e16dc6e3815706930a0c6dc415780d601b445385b71b2e13ec6bf84191b8e0d242478d0b0f4615ac16986c904fa35f446d92ad02ad229e20b8d0b0f4601ac45389971b85360e04482d301ca1c326c0c10d041601c40358df31be236ec20b85b71bed35f68e88d6c9af701c403786ab0c29342e01180190b6615742b0814b114d341e036806b1b42105c6d248b1883a3ca2453c06b21aa363a3d1c06b00460064346868b029e341a0abc0d300d6018401183af0f460e341c48d8d031e36046b08d7d04060124044929702ae4ac23d1c8ab11aa14842f688a707ae22c22a7c10d041606c4038806f00da01ac6ea8dd11b36360c6e984fb082e10646eb8ddb0b66153c99291d104fa14846b682831156236c6e7454f80d601bc68586c8821b06c42b5807100de04342a78425084e1e8c7d78eaf1f863f1c3ad85b71ead1e8e2a7803d084e04343d18d7b0b6616dc6c24d8d804600640a44d8581aa01c403080230032009474b8f6f1f1234bc35f86c9066647440a48d6d050606649b98e571ece0a7c1a190e31ebd35ee2a78427021a06c42b580711af63ad403888cf0eb63a5a6bdc10d21f11e8e2a78427084a043410580711fe63b649c290150d7e1e8c0388f85132f4d0436447a380460064276814b0ac214ca3a7c6eb00f1185e154809e8a9f043410580711fce3b346aa854f0c2e3de49a092008c2f)) (q (ReplayFast.packedGroup 6 0x7fe23881fe88e701ac0b08dba83ff16dc36481bd03fd0f3e09d806b02c237d4244808f089a0a346f883af1d6e01b46cf806f1ba2343403080990f5211ec3638dfd0cb236246f38dab01ca0744382428d80d601b40b08d9f1a1a04ec1e7844d08c211b46fa8489076636ec3d48717051a07446d588850d910a360b0806b021a01b46cf8d0d079e04ec2308dbb08e61284083816309e613ec6fc828d209614a42669225110a3e42239c06b02c216dc6dd43cf81ae03140138019097a0fb4290806b00da05846cf813b10aa13ec2d68df88583035c062801908de12f4929820b0d91058609d80d7018a01c420f842102c2038c1608fed200239cc7ba846f0b6e12f2160c16101d2038c09d841f08360b047eb8fd31cce128c7b142c18cb20584071813b083e03140388019274e353c738900d03621b24160918684930314013801907de02bc41385d305421c4c3a2822a8363009c00c84731b150586086803900f204ec210841f01ae031403886eb0f1e05847f69001079e16dc25e844d08c23ff424483b30871058637681b102c20924086813b083e01b478881072196441c01c80d3004e008c00c882507da209c26e8e71027235d40cc87b0904b034c011844d08d239c404e819903361ec60c78f468493043409d841f00da3c44083806f1f661bb486586eb0072018401380191ff6023c1d986d50f623e647e691830bce137427583ef02720664414847882c306c41e786eb0f4e04ec037806d04923c0432c8f1302c23c22124c3b50dda432c3758715021a00e409d80d7018a041c2db84bd08c211b4364882502c6059405c80bf03a209244428f4484931134375878f0f2e1bb40378061076610dc20286d90a6a09249ba8f36904b0434083813b083e00e427984fb051a14a426e8139033207fa387c4fb10a90f3e1e7813b083e3dc21e7c06d0276107c387885d1de20f3c2b5828d20de3b12387c06d0b5a3bc41e7c10d0dd61c5409d81071ee60e660ec84fb02c506c609d841b00de3eb420f8feb0dd61e9c038806b0cb23fbc7e98161892217ec16b86508277043406b80d3018a01c4037806d036200e41e783991a9a3ebc787817702764d347f68ff30b6e12f422686591faa03a488586ed220e07ec6c781990d9202740de8e6c827706c4086806d00e20e647878177079e00e406b80d3018a008c09d8ff708523fcc2db84bd089a11bc73680e300f21bb4883809d0332066c0c78f4282770434036807107323c3c0d88177079e00e441c8ff301d61d3c1cc81b1021a01b40388f0f02ee041c01c83cf10723fcc075813b0b5e3fd40ec8485104a0e4438a816106864a6c038806f1f5e01ac030802505e20b4c3f1808d01123f2c7368289057641ca09dc3990362043403680711e1e05dc0838039079e20e47f980eb02763fd40ec80d3018a07ec0cc88f702c613cc49b84dd0e1d24de013801907e218ec29448f783620e64038810d00720f3c0368f0f02ee20e47f980eb020e1c5c82a90cb0de204e489d84dd23063e5a412c06d00e23c3c0378faf00c20dac7f282df068e2094870413b873201c40d8810d00720f3c0368f0f02ee20e47f9861b00de3ebc2b59355270e266409d893707220d1c1b588f6926f24dc17cc3ab225a1ae209dc1b1021a01b403883991e1e05dc01c83cf10723fcc2b5938726aa2664075810700de3ebc03582f105a6442c37586ed0de60a2438a90cb0eba08748c1920909ba04ec81082f8907301b40388f0f01ae034c06280610b6e128c25e8e6d08c219647fc808901c63fc403c8fd505ae123437586ed0fc6441c0ec91cb1fe9209e0628027003202b41f681991b19128e1da80c5003247cc6c843999b2604340d883cf104e00e4038806d275a368435f827d073205dc03b8f1f1e163bf42518f151b4620e471f4da380da01c403781771e0a00e4062806101120aa441e8199025643149558f210e861214957483d8552080c169842b0df61d0c8898e99255520e61da8d84894701b4038806f1e0a09f477e820305a60ed406980c5107a07d41a18199049a1d24883842b1b0a38fa215c2a901350e660d8810d079e209c0388d93275a368435f803900da10ac07580790dd61c5425183991e16041c9048fd9119e20f42d783431fbe17fe0ec8160894701c49d68da104fa209c01c806f00da3c147d4810700da01c40378f0501d6207c03080790dd61c542ff8fbb05aa075c3f184a30902213472f84691f8117fe036807100de3c1441e88cf068616bc0b081d91f890e66075886f0c3600e4169910b0dd61bb4379871521b21d043ae827d10720d0c34a86b3102220543f4878d107a368c1cc83a705f10e6686c82d30406093c40f807100da01841a383990bfe16fc2de86d5045608b408482a902523ba471f81a9105d0e6617c848707321f8a6d1c07100da3bf47cd8107241120f606a80d3074520e6038806d107a47a412683771dfa0044421883924124082215c10d03620f3c0388d93275a368435f886f0c360f34413806f1f863f7421582d301d21e94408827d0d663e7c34a91e89b43209c06a80d300e201bc6d08177103e368c46785af1b5e10a47e18fdd20260b4c07481d9232243426d7c17700e201bc0308fc7202a3f8480b82d301d6442c0ec91de9b473684038806f1b463f1c80a8fe1200a0b4c07591549b4701c403784291f86) (ReplayFast.packedGroup 6 0x1ac70b93ad1b8d0d2606b80c500de01ac1f19337097a25fc70b85f71bad0d1609d83450692149c29183738e1e4d521a4c161068a1af40ff83cd027601c4036802700320fc442793372672149442e93550ad6147c25f84df0f7a1f742d34345879a009c00c886f068a0fc42978533109e0dcc35b880b0f7a0d221a2c1ff068a128e42e8ec5051b0a3440943f7843a0584198883e86e71a3c348933710d10d26038806d0d4e161428f84bf09bd0d1609d807100de1484309933883ff07fc9b5813a83ff07fc09d841d083e0ed40b0810d00d6082c1a283491b0a35e21a4c3b504fa1afc24180d3018a01bc03586c9050607d46c2838d071606ac6b58d691ade0df446d8d65008a080c07682d30686208494b43458416107c1da80c500d600646b38345015e40c4056434580d6107c6b384691b820ecc2269357090601ac1418db901da167425787a90f6507fe09d841f09420434083816100d6026401f80e7094607fc1a2852107ee4d5c6e08453209a01ac0378db700c2009c00c83ef109a179c6da837306910fde01380190b5e0fdc1f78639083a107c0358e132692114c27d895a87ef0264250904c868b13ac0138019068a0264250847883ff043409d816101ce00fc20f806f00d607fc1fb844d119e36dc9ab828304fa36e46da850985a61be21e7c373079d0fde0ff8027021a04ec0b0803f020e00641a2c3ef0ba6022420f806f00d6233c6db93570bce0a0c6da8db904060b4c154822b0e7e436436a83f7049d07fe086813b02c2128c0738089083a120c20f806f00d60184290852703fe4d5c6ed85af2692076427d8981068a386a0ffc10d02760584251852709ce13ac073803f083e0ed408380d3018a01bc035806103fe09f42d78509089a40ac3d8828309f607d46f78dd91b9a0e3415483731069142601380d7076a034c062844b0a9a3a2c36441ff821a04ec0b084a3004e035c27581ff089612842c185b883ff107c035806f1b6e128c27580e7007e02642508061089a16e41418db904fa36d41b9938903fd0dce10182d30c2e344c37d815b06e5128e073803f0132107c25083b5020e009c00c83f107da128c38987450d7e178429784f30f62119c092902b0b72142428885810d0a4dd419481c510ea07fa3d8c44d01a6031403585af205607d40cc81ab205e02741be86fb06861c6498b816703b236ca3a2c3b5083e009c00c83ed0e2611340738089083a120c06a80d3018a01bc0358061004a4d5c6ed85af20564d240ec81f503320e3404e829f0dee4b8c6f247138a661afc9bf44a3804e00641f684a101a60314251904d0ace14cc0fb86bf26ad128e013801908f20fb2239c5ad0a6a166a1e7c27d1b690eae1a1926c858701bc03588a71ba50b060358dbd08320a0c6e340bda2161bb48838039013e0a84083910b0dd61c5490486ed220e108401c80610046009405e809d054a06640cd82c104fa3ddc8398f6085833d2c9538f26857b0ed416040bd811202f2124c41b083e108401c810700e201bc03090091eb23e3c1248e590112038c13e8f51017b080c05e913b07ea49f2124c24904fa3d42124c06f1eb200e40308203049211a41418f8d1ed2023c1d9927d221502f6101808901c644ec375871521b21b540b183f7017a093a153c6b909864e4a146c7e10b4d07fe092806b26de071441741b18fc21e2a0b0c10d024a0584847806b027601b40d88d9f083e4eb44b641b1821a04940b0908f0276034c062806b02ee07fc0d884fb1bf216bc0fe41ff80d604340928161211e04ec9a78417275a37da0d8c1ff00d6058408681771a1a0494847813b01a603149d68df7090606c46e5936d03ea082c2d78df903b20a3422693690d920664037806b1ba203540308025037a0e346b8829f01ce027415e8ddc851b16bc105806b1a1a035c06a8027003200941f6926909ce256c36481bd03560e346b8854d11560a7c229844b054e37820d8c06b02c204340bb81b11ae202240ff806f1ba20494847813b01a6031403080270032120c20e935f01ce179c8c183ef089a4db40fa85af0a42149c0cc8df91262260404e81d90d721bdc40a87e30f1a0b4c16f83aa836301ac0b0810d02ee343409281b1211d07fe0358161021a05dc6868125211e00fc02380451ae237c46e581b183620b0c364416182760434036806b02c2367c08381ff1bee120c9af83cf03b213ec3898de7051a1ec43a2806b02c204340368d9f020e07fc6fb813b0906105c6f883cf03b213ec2518717219611cc9af806f1ba2018441391831b96080c36c83b31bea11a46b880e71bfa1e6a413c06b00da367c08380d3018a137409c819903ee209629088548f6301ac0b0810d00da367c08381ff1bee04ec20b8df109461c5c865847326be034c062802700320fb41f784dd0bce372c022916502711d16251871721960584035813b03fe37dc20b8df1021a01b46cf8107011200049b48d71089a209a389c06b00da367c0378dd105a603b49b343cf88e60584035813b03fe0f3c6fb44a388e60584035813b03fe37dc086806d1b3e041c1cc83cf9bf216bc9b5428d808a09e46e541ff81ae031423985b7097a04ec0358071051a058475b84730b6e3fbc24880c50cb2379c0378dd11bfa04346f880471a1a034c030844d03fe35c404483cf01ca118c364936503f61f8c0cc86f70139)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec99440bd83fe02f409d806d00d6233c06b841b1b2d035e0b081ff119e01b403580bd027604346cb88cf00da107c77b8421007201b406b80c500de12f49d6844d04160af47768efb1c7a0a0c13e80e31dde1424775420b80da4eb477941ff817a058409d810d03fe082c210841b007216b42db8229016601b4069806f00463bcc7768efb1df20af435f828304fa075471e8eef1dd63b9c0c78199107908a6210841b007216b42db806d00de01847798eed1df63be415e8283091e38f4777808901c60b4c38287e3220e1d04375807904fa3bac10182a9085604ac114420b83fe16dc036806b017a365a0ffc06d017a01ac124813b03fe0ed410580d3018a1b24153838d03ea365a153c0bd049204ec0ff83b5041601b40358da5083a05849ac86bf021a0a0c6ce806f1b3609f46cc82030d920114076802700320d246b182a9116e20d415388ab24d2148422683f10c2e174c115c6fb0e8608aa1a4c0c500da01ac00c80ab037a365a153c6930d66204c392817a849304ec05e81ff00da05840868039083e10847928ef70d7e01b41da827d1dfe0a0c78680e900da01bc78380d3018a07d46c28199107a39020ffc06d1a0e106c20f8f18817b04ec03880bd03fe106c20f8249069240242d788af03b20a9a1a4c161027607fc20d841f084202f4124900f0d7e04340bb84a284934eb412443358b6e0b0634586870a65092608681ff02ee04ec210841b017a058409280d7018a0b0412484bd1afa14cc35f8f7e8587158c27842c1821a07fc0bb881f0276108420d80bd02c216b416042a78b3a04340ff81770276108420d8107091e13ec1cc8855104a1c7c292884f0fb221bc1538578858301bc0308f7d1eaa3dfc0ec848f09f60a0c0018f6483ff02f4086816102760314035801903fe0cd416185b70b6634241608db90d92360403585b706910b0e08681250276058405e81ff066a0dcc038806d1aee16bc16183458cea19c428f42c380d604ec05e810d02c207fc19a8d770b5e0f3c2da8125020e0dcc279834505850f3e70384171c290b0e24781d90586342c06980c500d61b24141854f03ea3614169838b0f460df404480e523290dce1a2806b0a5e1a2c2ae84f1099a0dcc6bb85af07ee105c70384fb079e25ec20b80d7018a01ac013801912b6112c70184530a721e8c6d68511835202b21fbc5af01ae034c03580270046385470284fb12f60f3c4ad844b1c2214e422b8db10f4606a40c843cf9b0a41021b9c0d700d6009c2db85ad1b8a0b0427d8db912f64dd46d485391b82112c23283498692359a19ac345066a14c21a2c06b0d7e265c25093ad0a2210646de4335824a035c06980c5066a14cc26584f10aca158c0fb84bd1aed0cd606b80c500d61a1c35f852326aa265c2b584a1097a23546bd870e83ff02f40b0813b021a07fc12483450a664d5419a856b11a90d1609280d3018a01ac0118019099613c42b285630aae07dc4178191015a4dba19ac06b0d7e148c6bd884f10d217a443183d70c3e3822124c3730a6107fe05e8161027601ac0ff886f0d7e14944cb88550b5a13ec70384191c3107fe05e813b021a0494038806f0d6207fc99c852f0aba13c433d867f0c3107fe05e8335021a041c09d8521109e1ae440587bd03fe105c241871309e6167403588590b02381c0ec8969073107fe05e83350d7220443d2880b0ec210bc290884f07a621341eb88630d12157c05e85850d9223541fb85ec817b0d1401380190afa3b3c0b083450d7e043409d81ff0bfa0f3c30d83cd017a10bc3d288111d8902f6086813b02c207fc1a285fd079e01bc12482bd05061b5429088250b5a3a6c27d844d1eb63dac72d80e901791b56086813b02c207fc1a285fd079e1afc25145fd8afa05841a286bf03fe04ec08693ad04fa17f40bb8ee1094605dc40f8039020e01bc2d7882507ea13ec7e48fa30daa1bac88582831fc517f60b08345275a15f435f861b03fe0f3409d806b004e006421787a51022233c2d78e1509f617f42908ece8bfb1ae44c0457d8e7e15f446781ff079a0d1430d810d02ee10bc3d2881100de05849d6806b1bae1afc09d85af1c2a13ec37c852112fe26042fe86b28df3082c0ff83cd068a186c0868177085e1e94408806f02c20ed49d6806b1bae1afc09d80d3018a009c00c83ed0df21b242fe86b303ea25dc1c5813111c915f60b083b50e7e4eb41a286bf0c3607fc06a80d3018a009443788690d221acc4058813102a1d843f0878d0afa082c36481f51b0a210c1c6838b106a0a7c41f83ad05460aa4732473f82c20d1435f861b03fe0f3409d810d004e00641e7886f267221a427986910d66202c40888130f7a1e943f0842f0afa20949348249109e118490388590e27130c26f457d8b4e21721e7c0d7018a01bc035806102ee36dc6e182bd0506359c6dc803f255a0d2425e844d079d0d26035806f1b6e01842ce85ad11fa076424784fb0afa360a1a2c1ff02c204ec08680d7018a01bc035834502ee14443898349268a1cfc6db8dc30bee269c4ce83e3097a14842d6897f09f623f239fc06f00d64eb46eb85f7119e14842d7897f09f63852389c3b5004e00641f883ed0e1e170499b8d7b0d7a14ba387c06f00d6144437c85f71bae4eb46db46f992e604c4096889086931af4293852326aa13ec1a4897d0a22187c9a2897e8a23) (ReplayFast.packedGroup 6 0x4ccc1848e129e4f016c834814a8b97172c2064e91871a3a42791c23505993c861c492649e3f4c0c973862b2386197278ece5f25cd3c6609a91289e2f0e243644f1580b60fb2789c58b0b713c4685b9077225122d645a86b49e1f0c24786c12b25ad3c2e261812d1e13138484490b69e0f170496e4f058c8616cc30c4f03871a02a411c89809dff024404b847a9d6f3aa475b43e78cf619f4091423f87ce08fa77ec239246d17162e283e10bd13bee1f4823e9def1cac3764ef3892a12f230ac6ad0c293ba602d814e879713541e54e038d5e380a772cedb0cc116062c092609dc30a8c1d24edf87c2133c2784edda2420a8c8d848db8d56236a767c0971d9d3a0e3098e8320a13b6e17286429db30acc3214ed785ca0a7a703c0c71c0d07960f281708e8b010c3a24ed183ca04640b74ecf877a00ca766c3bd1ad6112a764c10702c52fd65fa8bfa878f0f1c2254ec586e20db40f581708ec71d8c1904ebf8ee6200429b83829d7b05b41b84ebb86224bf275cc371023a1a1275bc6af11b53ad62f58681067104f609e80329d671c4c59f4eb186260c540194ea9862e3aa2757d07d0d713aa618c80329d4b126425e400380ce000a751c4a70b4d3a8635784d706321a1274dc5610d913a6605492e09d2b05b49244e918ac2496208bc115022e1a12747c0cb01b607f2746c56708f53a2e1848307178d3a260fe81c49d0f13142a04e85863e138a741c6ab0c213a0605e88a09cff0eec2084e7985224a541454e778986130463e45858b0a4c0a598c4c3166139ce3258b269cd3192c5c946e787221b9a1b9c6ab0d0a172c1b94e6787ba13c2732c22f047600ca72fd3030cba470c32d4e5b8b2e1b2a6d8c6951b613966183813106453956183869b0fdd39061eb87129c7f0e9c93383229c7b1d843904e1b893a166a70cc37b269538562b685a08a0713142b685032265384e09892c49c230c1c9644e0d8d2648c2703c0db0979381626a8d64933b267429d4e0389aa1a126ffc391107137f62b5851e9bf7156c92c4df9879a1c4a6cfc1311b3d37d61e9906a9be712846f7c56b0b3d37b609892cc899315ac3674017898e132400b4deb8ad64c0a6f4d06f0d6d379600f803107d917be34485c124ed08fe31c823f0bdd212605e88489bc712746c94de1899635926efc0cb0b35377634a869317a1376e0e481cb01e207f26ecc3910d9d2fd62628bf49baf03742cd47cf8d5a097c2e0862f0c2112fe25f866d215613c23e4c7870759140e3e787c90a05342e68583268157014c0554dd585fa0a226e9c225168503ce02980f30155373e83686b69b9b0ef402d83ee9b97171c11885ea9b871aac3424dc18aae133402e805909e12cc62628b309b730bc41d64db78ace43026dac13109c136ce1eb84de9b630c1c40090b89b5f04c44b94dad81e202aa6d5d2c509c936a618386990dbd36961c890b49b4731dc3268b0c9ad335a48124da1813206926cfd2c5266536763e1872702f1366e25b865a9b330c0c8b346a38d4618f41bc86c09b271a743654d91860e0c826c7c3c72625363631b865a9b170bc46c4c4a10cc5361602a80ac9aeb0c1c6ba4d8385e20b126c0c61d260135ee09a8973a5f625ca6bcc0f5015935de5bf864b16e935d610e832087930f241de86390bd122162e088849adf0bc44cb4d6b892a198249bc631126d253605e894c9ad30c1c8924d67826a428a6b2c6a70d09358e8948323060e2f2268cc6ab0c31344e15a866091ef23dc35b4d0ba1761ae2683c56307ca34624d3c393251d268605e8954924702f449141b183620eb24cec7cd246926660178021029d258e4b186b8932f44e435b498185fe0b324b1c5671016204c3de87e112c525fe25b893092fb23fc330497b830629ca4bbc1e5023206424b9c6b7104f202c3b087bd104d25b689286b892b718ec42a49378d3e183a498c2ff0cc123de753880a91b7135c34248d5898648ac84184de919f04d409889b2918f499c1d648b781da1c0a3e5c4c10f951f6e84087da91631a9c29848af825a426a455d07f0d69229e33886c8912348cc84991208f9704d43e548858c5e17aa3e5c6930f9521d602e847c90d32684812486383ba037a42ec131026a26ea42cc0bd118d215611c85ee909f08e42f5484d817a21fa41fce5509c920f605e894690731a7436748358c7217aa0fdc1dd03f520be24290f0905318e42f74827a14e1382412c0eb264d20860e990d6903f03ac998481980ce4aba403c1d920ad0e7616d839c9007124490647ff81f6206a3fec48710310fde25083f68453077411447f181fa480a084c1091ae9185e02086168f67108445847b18ab24bda3d1c68b25fd1d1607391ae8e830ba4952473f81ce4762387c1db100d1be616e88028daf01a43ff46d5806e1ff215ec481057919d60ef81708bfb03d492945cd81c61fc22dac5fb11250f3e0f483ce8b670bac816457d8c66103a2bcc547122d153e2fd84a28a8f022c04692328a13127c28792228947486c36b4441840e4c3a215c58f24c10fde20f8d94879f04842a340ef84060b7c126404b81de012a1dac4cd0a99054e0f4815286e717340194349877640d215ec3b1089e10da024c0490846176c1ec42a7a3f20e8a124c5cf08821902114c1ad25a20642105c561206107fe028904282c30084206413b8b7a043630e8f8a81af)) (q (ReplayFast.packedGroup 6 0x403e2b183e31dfd403604880952389401e00d802b200d402e1c5868d1d35401e17f8244a00b19f4340860ea0070bfc32e4d958c3610846ca50018122025496a40cf819e03341d14fff8036030c8214ffd9c46176c7174ff7812e02543234ff589e605c27f8c4ef07e13fbe35293229a27344c3214feda4ae47c423c431b806200bc18d4fe785fe45ca0abc56307c6055c92245c78b8e08cc9224fe5871208d41624fe38b1e46227f0c30d02520c8a7efc0f725293f76343868b0a5d3f6e08381d902c53f0e0cc8fc29fb315248244165820e05927ebc69521d636427e8d0b309913f3e3258a349f9b0e9c8968d809f970b4c1274fc9994e04d455b4fc788de48827e2c5bd1b513f0e07384c908a6487a7e0d10701393efe0eb8ec89f7b03ac7944fbb841e16927d4c13515793e8e34a88b49f431a2434591689f3f192c6504acf959e04c453b4f9d8c96335a7cdc6870d1a294c0988bbc9ed73dac32d4d8d8c6e36347b5cf6b0cb9360e1c9901f074a0a546c140a381460b327ccc1ef0b353e5e17691c89f231a2c1c691fa9493143c8284a31824a4b6a0f5c68b06da0dc40f58eb90f4605c20a9d22502a6152a4e8c01f234521867c88a4910c22534326864b13a228c42e492150c864c0c973843f03de4a0447f908a9f2321844a68f1e9f1f03dc0fb4eb79d6e00ca78fc62b1e3e196a7c6c6a70b321b3a7c5c49d24293e1e35286109efb134c1e34f7786160c8a7a4c68b1e913dae6c991c321093d8683584c120f13bc62e486429ca73bc47294f5f8552039482f4f5b8aca13c27abc37723c53d1e25b91f49e7f02340458f3e8a9f12442a74f0781c601f277cc49708253bde80f839321493bd633685049de3066c795422b80820aa411586169ddf042c0b14edb8b863b6a776c10b030d3b6e76d916e9dd7085c14f4e9d87820fba74bc21720e5395e01b807a9c8f0c3c1c141ed83da05ca6ffc08d0116391a6edc5e511c93766018802f063645426e7cddb03be07220f2c11903c9371600e90429b2f126c1e184149b1717d499587510fda189a6b5c00f165b005483146578926195a595d17b0511251e2219224914b15542c1854c8857155c21548a381d2456403e461f8c3e2cbc58a88a51146186c3108f1d1659247624084ac91cb0174122461f91ca2ba448e8b0b06f22bd418389c90c3e2c94350852316464b240988b271c7e163c6ec461f923a187c596894706f22bd24a3c9c902be1a6c4728ae9060e2c2c9738391212d187e48e8b150c3e2cac927861b125709dc32e491d8c364d2a472c61b11ca2cbc48e8b2b06f61b0434f8b2d0c3e2c5248ec37b047a47942f548e5923a2394596491d8c363c1c5958623162923f62e4868491cb188458a48c38f861ef43c687dd075a362c2d348bd8d4e1b2c2c7886f893a112a415c5c90c21208e14a91b08f9335ac3204785897244623b5cadd1d5a2b6a382c639246d182630d92368447088c89042f581da121417a45a580ba3b3a2b9c56b1bfe0e9a296c1dd012603fc87344ff81da12b227ec063228d13e6304903a89ef061c77b807a89eb03ec03581ef22d9132624483b307fd0ff614f82190c810ede0ec919e876b03d424a8465015a0084225434d8b86190a18fcf6b0f0d09462ab83b4841313242d040d58d1647ea030cf6100c214c442c884902be373c9aa856b0d9e0e444a6856d0d3602f4183834d0ed61dcc3de9333128e252c2ab84cd0a9a05fc7b1890881a74b2c89440bb8722132205ac0e900f902c62b585a080c301842b5938a80c3248c27b80c501a607f427f894d109221642b68573017a01c403580230032018427e84fb02b236fc99d81771d2e05240a784ef1ef200f449580b101d2265c3e4891c81630664038806b1b7e0354012807d0dd61bb439490d9220e061c8b18f2f1ebe06bc14f8e570542026a030c4f7018a034c0fe807100da3bd427a84f900d6365c778884910b213fc05e80610a5a0e9c3c487850e4608240bc812f024e02c403e86eb21b2093412880bb07fa3d1a058c06d041201ac6cb80711dea018405a80b101d20934777874904ee1b6477583b7063e1b7a296cdcf1bb113fe038806f00da3bb427d8f5689ef25349aa84f71ee621ba27bd355017a034c062807100de01b403580610a5a16947bb882b127e07f474e891d024a13bc3e48ef91b8a3d6c7c38f7d225203a427b815909fe00f41d7875f04123d1a2d2c94d26aa034c062807100de01b4035806111ca208c81486931012204c40a88c303fa22f43f0878d11fa265c1d38ef90b4a37147ad8f8709de0b54074839709ee05642418f7d0e0a082401e91ba9f07175c89b48fd80da23f274ec0d3018a01b40fe88fd91fa3a740bb8ef89f0341dc0cf4dcf9b9e1a744d04dcf9246373c34786b7102a1e347bdc3a7072215ac3684f779ee625326e7c68f1b9e25327bac6b10a613dce83690289ed71dcc7b14f69830644ca7b3c3071e193d8e18483829ec302f44a44501898214027acc41b201d3d5683690be9ea304d42724f4f9f5e13ec7da4f4d80de01b4340867906e13d2e18486de9e93155c3644f47a4fa01f21a5c30f07260d2a40fc483103d0e760e9839c9d1b02a4746461781ca185a2c0c5550b013d1608886748eff01943bf4f4389023ffa794c425007a01ea463c08b26ed1f264639128855f0ab415787c89c27) (ReplayFast.packedGroup 6 0x1e4c2bf41c7838e10ee0e786dd1c6a0d668798e20838f02dc716843b1c560d640e3443b88fe100471280670232387c04591a7003a44ac87f90c921f638ec21d849b092a38c471a85fb2172032c3fb90431ac110ee08c8e1f080238947198e3b08fe022c8d380670e1a1ebc89587d7247e10ec29c8e37093e38c42fd8650887711fc017801d087a10ec1d8844d07de38ba05bc1191c3e074c2008e25234e04140118029039e38ec30680e10dba037c71a8497093238c471b85fb016e1fd432b40b78dba38d424c8e37092a38cc29c80b70e5e1e4c0c3857b0332167482d8e208c1b38ec08c8e1f03a6100471280670116469c30687ed21fe43ec68f84f30a2e38c42fd8b2d0809347e08c8e1f0116469c0e984011c4a019c3f6912b0fae00bc68f8e3721fa17ec2088e30a1fb469c32b4d1f8fda00bc8f08e3103da100471285fb0232387c04591a703a6347a3f6c11b0232124c248848d1c6e38c471990651b2d18360e7860d0d561ab40b9460d823a046c68a88fc88034354200460b8922362c6b08803083e09bc87e85f31c71100608e811b005a345413184011c621816305860d0d09100608e811b005a098c71d85f10232387c8d391af0fda358430284910dba03a471a8e29092a12641378e331c6e38e41d985390842458420046058fda18146b051af9c76008c01481cf01be46bc6b08d8b01f638d28d7c0290046073c06f80e1023a046c01682630232387c8d386059a2a38ec24885f10116073c0b986ab0d0a181471c8421038e43f28d3d1a71c7546a69468e20a34f469c16b9158a34f38941708e3aa3471b2c8cfc6790c8144f60ed81c706b238b2015c5f505c2093c3a887832279009601681cf221617c401282591c4900968cf802b004a073c8d1808d011e389c71982e50936445406f51a385c2121c36e820120c5467e015802503b2075c71b8e211c5a127c3a0512585c213ec2fd9124a32b121c17190fea323127c8d3518fa19211028c3c7b909551b7607586dca30b00848215183882e46fa8b8c6251c41425e84b8d60a2cb1d6471d41cf9c4218946b081cf1c75433607486dd9c4218946b041cf8eb21b7471c80631c42077c0ee81e303c2387470f8e371c5a43347158e2505064594171808b039e036c38688050f0613cc27d865522db47fc71846dda2e2389417085f522da387471081e11c5a0d1c129c6dd04a545c68668e1d22db077c71047598922124c2468e310eb238da8a8c4fb080543368a890cca2cf1fb46b050cd8fda459c04590cd1c3d459e6b08e2d05c6073c7158e2104d609cc13381e31c5238e47118e3701d200ec249931509fa1f5c2108427085219547188e2f1c6a17c481e516581d238a28acd1531c5145568538e38a2a709ac715515183c238828a3d2231c5d451603892bb01be4a0416782ef05d2389c7128e29040e43d412787510f0646da89ec2e108fe19527fec0eb09f93f7e07e91749b1709b413a8e290c4e38e2312c6250fdb09c47154625a2fe38ec71790971c7238942fa80f71fbe388c7fe8d8b2656106421187511c6238d43f684970b6e189425e86b11afd362e7118ffd1b1544ee1418e2aa273109c898c40f077638ba87ac5f51c75417671d848701da17c416780dd09e643d470e806503ae095471282eb1c4e453c168425583ae01941a388e121fe4444889801104a92386005800d11c11fae07682cf05de0bb47128e270fd6388c7ca905d054543d620490f4a25b0b3c17382e91c4a38b41038347224b095438d9316a233143c71b43659c3a0d94716511581fa3882885c16f1c39438e27984fb21c509ee13d8e2280d701ac07c80dea1f3107c2d68e34a1ef023416d90fea1d7454493c435b9c560d6c70e50e781ee4a346b090d700764382871c1751c394386075807ca1af107c20b8d6122fe38ba151c2a305ed43561ad8e2aa19b077471050c1a0a238c285dc08d21ed1fae85a87eaa173005406b50b581da0b8420f854ea16717d416987f3001a4c2a3f9c2d300ce418c8788201040e0a848398e268fd7358413dc27b1c551e9e000800d21991d665248e328c4f0b5c2f984830fe60b5c076875905ee17cc20e87eb0c9a189a3acc2d70f4e1d62401ce2905ae03b420f854f1c4a200c855c2671c55200e71490ab1c72107c16b80ed1c4600ec03e86eb0f4f1e9c40150ab85ae03b420f854f1c4a429e1398e2a838f073c71081c7023205cc70f81d5214b144c71b509b81ae38c284bc2871c550ebe2fd83af09221012384c0df0e121b2a849c3030cc603ec149508f94662b0c6668cc51e1630c24e4c9c913a6193c51949c98c9a192c4e449ada11e26b27f2c2ff1fc9423e3268a3a8a2b1454285868494bb03b43a94a558c962cba4d6c9ad211e29740988a54a11f04ac0968aea935b272c4d68135138542262b384749ca7394c749507f81d6463c48e50078a2e05dc6914d4780b6054248ec44f12390b2e80382ca9a87350c2fa85f71ab9350e6a385f31a8541e689884ac8e070b6c38150778b6e14ca7d0c0571f4141be00983fea0db26fc566813114e941a607a84711d49417e1fe8644a0af130c4ce504f8c9a2c22817c64d0c962c520d8c1b10b41382620f84171c1140b692883ea9ed74aec7b58d930cb615ac2d693549b87132c6e1500185fe400280bc4c3025a1382809d02520fa407a808c6b10a65))) (q (q (ReplayFast.packedGroup 6 0x42d47148e8f254506362d780c901ba41240c681fa8c17425c71c427b9c4209ec064860a84f738ec13d860d1ac2097471891531005183612e8d8b1c61182e0078e370b5e073c0fe436f893a3f621b3c59d095509ee0078e37004600a471a92191c4109c60118029039e038436e80df093238d2007c27b1c4a003c8669158801f071c70f8271001e0d0c016827b1c4a0bbc131926d1c4e023471d85f100ce38740ec825d1c6201948d380230e1a182c3d08e350dae38cc2968e20801f09ec712827105de019c70e81d904ba38c427d81c71c3e048408f91a7020a00b468a83b70e3e1e841b79111011a023c0078e271c6610142f882630c7e0d9c342436f84ba38c4866860d1c52194471d427184f6389412e8e3104e20dbc8668e2905ce38ec30686518be609bc71c436f9c5a194412e8e31020a019c70e8271076e1c7c3d0871904f638940ec84fb038e387c08f8065234e00b488890f7001e389c20282eb0be2098c354836e8ca309c412e8e31020a019c70e83b70e3e1e8413d8e2503b213ec8d3826b0e1638a41ff90cd001e4442138c27b1c4a019c70e81d904ba38c427d91a70686454c7148e2b219a09c4133870b1ac2388c01d807d0dea194427e87a10be24e8a385c27304e238e42108d6084f71c6c714825d1c6238ec2fd827b00ce38740e7870b0f3e183213dc25d1c62019c70e810505ca0ba47138e2d068e09ec1db479f86861fb21f3c5fb07cd1c6e866870b80ce38740ec825d1c6213ec8d386f987ce11ce2fd8e3a87cf1e7c6b58404838f38ec1f38e2500ce38740e8825d1c62469c2fd8491038e11cc71490cd0f4e0d1c38d8e2c88e7071c06e825d1c620f9c71285fb00ce38740e88105039e0b941748e271c5a081c896837f068e449427986f90f4e38dc3a486dd0e5638d4239818a838f097471883e71c4a17ec0338e1d039e1c2c0e3860d0fdb0d1c1d18e2c838f0974718849107ce38942fd80671c3a07440458065234e44ac38690c90f421e9c3f68e29038e035c6b08015000a10140af90988fdb019c70e83e71c4a38ac12e8e31092207448d3808b00ca44ac86485fb04ee4cac71147a784ba38c424880671c3a07448d3808b07ce38942fd881c8e170974718849107ce38942fd80671c3a074404591a706862074306c25d1c62019c70e8105004600a40e780e10dba037c71a8499092a38dc4038e3287cf097471880671c3a04140118029005a073c1f3860d01c21b748668e351c520b9c8ad916f04c6125471d8e37068609bc7198e390be6201a306c60d00ce38740e8808b04ba38c48d38e3b1c5609cc1388e391ac217cc8a0460f8b5a166a306c25d1c6213e62488e3a87cf45540bf825d00ce186c1f390050c1e19fc091425d80ce387403291a71a2a18342f8916509f2389471d87a71c3e022c0e8870b0c1a13e4712825d004600a40e780e10dba037c24b8e348f4f047c090860489f3019c70e802f09f207648c88e3689f3019c70e84f9068e38b48d3860d0be2459438d8343039e0e8a38dc2e905da38a471390cd217504060338e1d004600a40e781008c1b00bc306840e8caf4154378807e8203470c0808e2d22b60d1c7124655807a1b7483f84ad1c6611349884651a34e4074713808d09f9183627c834300ce3874017802d01ba032c1318e25068e38b420892911c4113e60338e1d234e041401784f908fe127c24d84971c6e38cc71a81d9011e1b7488884f3082213e424f8e3700ce387423f81d9092e38d436e91a7093638cc047806522561f5c71d85f10ca913e627c857f9c6a0d660e7835889f300bc20691190dba00bc20785f1081a135c27980671c3a469c0828d1503b21214888808b11c2387c712811f0c09110627c8e38882b02d4002824c85331e9c40e427b8e361102060d1531c4902de1a3824c80cf38ec05b80671c520b941738e271c4a03043a4827b0be23e5213dc0c10e9202dc0338e2905ce38941728e27040e426c05b80dd22f1030608c8e1f016e019c71482e91c5a0b94713837f05ce389410391a70531019e0608e3100ce389405b80dd005e097428b84148183019c71291711ac2018c08c8e1f016e0bbc71682eb1c4e43340648105039e1244410819903ea3882033d0cd018238dc2498066838f43342fd938104f5019e0e380670232387c04591a721fe43ec89590c9039e15fc71885fb01ae207400a8343080a13cc0b9457f816e03740e791bc880300f489840c1805e030424384911c6a183471840c1a19a071c08c8e1f0116469c05b80dd005e073c0608e310bf620741a19198838f02dc06e80c90232387c08e811b005e008c01481cf017e07540e98e371c4238b4312874105de38ec6b08e291c4a071c71890b521e638d20e3c1cf1a2a451428e8e390c06105205bc1191c3e00bc0e3857f1c6202dc0ea8e370183147420640b78052008c0e781c701be38849468e3b1fbe38a424380e1016e38b42008e250232387c04580c10fe5183628e9034818315fc71880c11c6617c428b8d968aff38ec0148023039e071c06f84011c4a469c2bf40c19c7600a401181cf038e037c2008e25234e0304718857f9c420384312928d087b435c2a78d608183071c08e811b005e345406084150d4a23f2060ce3b091a00a401181cf038e037c07084011c4a019c08c8e1f0116046c8d384f320ca38dc0ea85390182) (ReplayFast.packedGroup 6 0x3bc3a690d920aa1bac98690e709e6430205ac0251c4203fc1788e2b04e6197a000ce2d004a02d471280c102ce38bc8d4800f011a389c10a808f1c66009406285a51c46022c70f800b00020d0c0338e1d019645c425091530206035c3758715261a13cc9118e31076e38dc0c6c5af06dd035e8b88d61004a0384065807d21ce035a0b3c02502ce05d688a8e2882cf03040468e27004a46a401280e102ce1bcc3ae82f7054216ca0b3d171038e3582060c0671c3a075c01280e122e2358403187e30dd615fc06081c71c5d03060338e1d03ae45c46b08063004a03843f186eb01960314061800f1a2a12848a981031c560d4c1ae80c11c4600ec87384fd01af38c421484408183083487540b58686019c70e8e2d03ae009407080cb22e23584710928d01fa38a406081671c5e488c718841f01ae000400691e70169059e01e81c7084a13f4375800d21b20932060c02500ce387471082471c5a075c070800f039e13cc357880504aa0dd470f85f10d06063c0cb855b0182143c97c40c1a2e23584012928d00ce38740708e312492107c06b854902cd019e012911504ba094c0ba86eb0182389412e84f308e6144c0338e3682eb003c0e7816f1c520304712825d09e60d0c85282d322e23584012848f1c424a3486b802b082a001c8fb87508183003c0e790d502dd019e2478797004a45c46b08403083e46a2012c1751c62081c012849f018238da012c1751c6200940338e25040e063470e81d71c5a45940e780711c76451471c92811c4e0b4c86682590de61d741518e2b04fa388a12ec00f039e05c212cc25906b238d40ba8e3122e235840e3914684b3081c0ba8e3104b238740ec911884b305d4129c5171c61081e1ac8e3522ca05d47188071004a019c71282d322e23584866800f039e094c71382071c5e00f421281c709fa1bac047800d21b238cc126849b06864a041388e2c840f05d471883bb04a6389c04a83591c6a05d47188071004a073c103840f2502037c206905d1c59081e01280671c4a0b4c86691711ac2018c8b281751c62126c719808f0e1a1e0c1034253a2ca00940338e2505a645c46b090cd00c60b443eb82078ca638ea0e3c03d084a43820c6c1751c62003c0e7915c82eb003c0e7818d017e05d20c6c00f039e071c1a1910b031a45c46b0802500ce38941698473219a128c0e781d91c6e388487c81fc82b70d0c00781cf02b6442a0e3c02500ce3894169847304a638ea068c00f039e13cc0ae80d0831b003c0e78175838e3fd40c68489091e38cc0ba8e36831b00940338e2505a6433437c417582ea38d424c91711ac2081c20d90f90319081e01280671c4a0b4c8b88d61219a153c71d41c79c76071c2f891711ac200940338e251c3a05d471a82d3219a073c2a7849107ce02f485d84fb1c4e38dc24c928125cd071e70e802500ce389416991711ac243340318e3b0bf612441f3889320c620743f1800502be1d3a0c6ce2f08c212f20bac02500ce0972080d0b51c75035e03187e321fe13f438386eb22260014040815f049903460b88e1c80cf019c1758e27004a4334855913f1c45019e033857e81830304715406780de009417881cf214e38e495d80df00ce071c0688e3080cf45c46b08e39004a433400781cf01ae38c424f849b081638ec71b8e3304be09640ba80670319035e01280d18c4e38ea060d13d00cf076470e4025804a38a2015c41f21c1009608080c121ea45c46b0802500de01c421d8e251c62108471582771c4600ec03e86eb01ae38ea012ce3b2576186c8b88d61039e081c0128e250c260b84015915f01be389c21d82e9011a3e54716874d22261e4c06880671c3a075c1a38759053103468b88d61084e38bc2848759103238da012c2071c764aec0e7915b004a38c41328e23087609ea012c47f05ce4aec00781cf0ff2101c2058e3506b600d4068826100490d6e8b88d6105ce4aec0e787f91c6a10a436e90e10de61bd43ea87b90c5212c4358859d0a61081e10380c084f745c46b08421007611fc00781cf243a01f471986eb093a1e5c71b840322a20d6c87142079c7645c46b081cf05c200ac8af8e2708763e5486c86eb040e38c4248827a840f45c46b0913922e23584200807c805700ac1038e270566080c711427b8842128a138c347221509767128e3b216a189c30541c79c5243340e3820d042a388c89f8e26838f126c719849f1c6e38ec866800f04c6071c8b3818d885206320e3c1d903b60d920c6c063011e0b5c23f88b709fa4a4c01a83bb01a1035e86c879701ae005493a4167811e38ca080d13b1c71019e00781cf02e205bc279851d068638dc387874b0a6a065c70f400f84ba38c427c8e3b00ce003c71b8023038e387c0808e2922ee38d412e8e3104f6389413891a71c42189421e410184ba38c413d8e25001e38dc03380230052388431292191ac242d471a4067831a09ec712825d1c62019c70e91a70c1a040471d85fb04aa38b417482ed1c52389c3f58f951c6a1d443d092b3075e38cc81b8e2e820303740c6827b1c4a003c71b825d1c62019c70e810501661b748668e351c52040417281671c76389c38e85fb231d183671d81c71c3e003c71b85491c6614d40c6827b1c4a097471885fb2569063612e8e3109e609ec712800f1c6e071c70f80230052388431285af1ac238ec0c692191c6a)) (q (ReplayFast.packedGroup 6 0x28dc09a89e0902f2dec4ee8f0b16ed201e22f8481218d20160c1812b0fd9200e3de92cc8fef0e9c3c387890ec220344c647f5a0e24b323f9c4c3026a3c223f6cf8122511fae3f58acf025a04ac5d247eb947e270409a89e88fb7485c04f47d78726391a3eacc6907a6316a03ec3d700f91816362860506e91f3e25b86628f5f04d44d947a78c7a3daa3cfd0911d3e1d943c9c7250fc205f421485a68f0707e474947598eb22a4c09889b08eb304d40958a028ea30a2480e82c685bf0b7c16d8fa48e9f18e442a474d879a01f23a5c1e724151c7697c8513242249820c7c18f0aa11c6e08f81948e1f18f4801441d883a3822386c68b1b8513fe24384fe8c5318a4973470b89124de2383c483230516ae2d590688dfb077c87946f98ac6399a379c5c91f0d084e1098dda8dbb038c72b46d7806e3c1a12ec1b704b906460d381908cbf1a9c72d4655811237fa329c0f51f8d194618c8eb882771a4409d4629a68a397a313c68d1d7518961dd83c509e1183624b84008c1725a47644593a0a20d2423c457f81e24882288c0f10a2102de2a480b68a9f0744777451d871a3b5a28dc057077a11a41f744f981ca3722272d03f078610342c091ac89634d8c7f944ad8b3e14ec25084312111128e1c9847e821b0c3c08644918b261b2a23fc30f211911ce828847488833cb4389443d8d16498a21dc135033d10de2ca91a2882b037c2c991a2881718e477e44078c72213a177c4ef05dd10062db912e87cf016c7f8425582be0952192c30906490ede0c18393216e238c72343afa16e497c70a43ab898a114422d853b210641aa1b7c56b03610d96187880086bb163c269923c86b71ef4742880082f7120c256406580ca018c0bd43598a2607b21abc12b02622a8a0a9c4cd0886054c27843538c3a1a4488643478ee61f34861418f831e06540f4854a85df016c4cc83f085d7007c016814a85c30bbc8e442d18192474a151c63526b50a66836827b84f604b409a89e684f728f40958ba284e31254225426180a635e20c8c11303ba064212ec0f104b3014c0564255825605e471e909084a71a347588684849f1a9c366424d8c9e192c5a042478b421f6c29d421588861912106c6311e39081e23886c8840307bc97341cf846e26020d6c3931f45061e17e865c82eb0f94161416782ce1a4467b92e702ce1a4467b869517f61f3c67a869502ce2fec1d0839f130e1a4c675894d0d1e19343258b3f1996396c47f908b0e11059e8a686930d2233bc34a8bf30f9e33b434786cd18fa0e4465686232611056e35c81790e4a204a081c389046a3d5a080c5991d29035e017802102910346096813114e103160628ac702562e72062c12d026229ba060c097093a4a8205cc1dd1f1d02de0f48e1a816b07a40cb4081a47e3a74320407d826a41c427240678ab200ae3468f16804b192c61740118c963122007c4490c81003611c8884801712140ed87e2800f121407384530a72061c399872f0f5e1bf421b80070139001602b8ece800710fc90a40019c42000401280fd1c520b5c71d4001a2ca000c7128001004a03240e78e2b06ae0e8a001c1cf0006388c10180250192000400286eb21b2464a002c0031c46080c8b88d61007600040338e1d004a03840658d1500fa388494680fd038e00ac2148e291c5e38c471c80b524460eec81d84f30a1617c4303932d22962382001c025018a45c46b0800f00063884946800b0dd6071c71780050ea2444c86487a1001a02340478e271f7638ca006d1711ac200940338e1d1c424a340e38e2f01c2018c87f931501a238dc2848e31083e46840154005804a45c46b080031c424a3400586eb038e38bc02e800501fa38a40008e2b01c209340ad827d1c7242cc71d4005a2e235840e38e2f004a0314061800f04020014019802b077638c2005c00122e235840338e1d0006388401280e100c6003c68a90d900161f8c0ad81d122c6387c71392a720ce06b4364400b811a022c0068e271c3e0eac1264003801638a4000802522e2358400880031c424a3404086eb0dea43643dc80b7020238c205bc02500ce3874710928d03b238dc0e88e1f0196031406191711ac2003c68a920f016a02dc32a8e2e816f01741dd80330402414c127851b0be2465a05ac02500ce3874710928d03b238dc8b88d61084a14247174081804a019c70e8e21251a076471b80e122e2358479480811c5e435c2848e308007002c71480671c3a009407080cb22e2358403187e321fe426400186eb222600142798081049e0fec8b6401180ce387401280e122e23584046808b0172389c70f83ab21a1002e88a8024800300940ba802501c245c46b0806300ce387471681d7001643fc88987190fc61bac06580b51c5e000471283471d96207420a80b70afe17c403a801100564c3471884f3232d000600080671c3a38b40eb91711ac2018c01280e100161f8c37580b51c5e030401a803b1c46083401280c9018a030c8b88d61001e098c2f880331d9e0eec71982691c62205c71c40c180ce387471681d722e23584031802501c2002c3f186eb016a38bc7108e2b251a099c06b8e22801738b40338e1d004a0314007808d011e00347138e330016388c10785a51c5e02d437590d9016e42ac71240b5804a45c46b081c72351002e0478e330016019c70e8e2d004a388405a8e25068e) (q (ReplayFast.packedGroup 6 0x443c3c583a707221b3c2b5853d0a7e19b4302c431070e129e14a864488a3116400b80651fc60e245bd86a7094a186c46c84510b4e1f7c40686290d6e1a445d744518c364d4a032c183216e1ce439a873d101a1c8c840910f0fca1adc35c806502fa16842d386650cce10a407585710ade15041c18387011e11443814459871a0e245338a6908b2269c5324459871a0e248a68a7114d21abc53584a5071a0e24311862114e6003453a43e991864b321abc6330c510c3e92d909c802f4aec00b40d1832a048401784a6802f0fa41c4838d229a005c1ab80d1061e1abc5bb84a50c3611643148ba288b30e2430e840b17410fa61c4838d229a005c1ab80d1061e1abc1f489dd094a186c1c484590c52279a22cc3890c3a102c4f243e9802e0e241c6914d06ae034418786af025a29a4252861b0c5229d430e840b14e503465cf80d113c50c3e00b830f07120e34532835716b204b44ec4357a29a3f8c1c4838d002e238418781250d621b1c1ab83e916ba2d545af8b530c461a9c25243e98d8e0e241c68fe3024a005c42c84cb09e20fa41ee8459094f1abc38d819312ee036c0f48e9503ce18142074459899605d427883dd25763aa422c88550f45116675480330ba21e8a1f4c6af0d8e0e241c68fe3229a1ac4092830f11c2005c1ab84cb09e235dc1f483ef003a015c0ca875308b22e5c5ca8623094911660fc864b175a2ecc253897b1c86116479990371e611d4e1c48b8d0c962e0a1f4c1250d8e132c2788fe3078223f21abc859099613c476f924b07d20d5c96f875286af07e45ae8b5516b62d5c1be8a65094e060c7958f711c0e064a00bc30f024a3f8c1c686c7002e1dac1ab84cb09e23b7c1f4880712461d4c53d812b13d9201e43e812b108d1d4e2658ea90f4617bc4cf88550326036c0f4840f1d290d5e00b8357071a1d4a1abc38d002e04d41ab89b28ed7005c1c688cf002e0e343b58807142e04ac5544807871a005c3638125099613c47f186a711fa4aec36586810b9e17442cc85130326048c40388430c9600cc0ba8a10900f049409589230c9600cc0ba8aa08ed70e3400b875386ae284a372c7dd0f0e0c7c1d344c78c461b946d944a58d72204c3f09309063f02ec2d042998fc2082214bc6230c422b6c0068adc84f70c2439c873520ea420488791210a7a0e1c2638205052d04ee3c3878b0e6e1f343f081a10a7e168c073880681db0c7c1d3401791c20e34150876b04f6005c09d80ed074e408498487890f16176440687e11572168485f856b26062b82076c39101da1ae435b86910532188c9738aba85334b9c57040ed872e0e544058813102a1dcc39287e10f1a151c03285a70b4203b41d6413b802e04c43b5827b11c20a8409d86910d6e265c40588150ee61e342a383a7072a0e5c34886b710261c9403287e10b4e1684076c0ed105d04ee1c6884d061e049436386c50276132c2788edf07d2003454488950d5e282a09dc38d001a2b3200bc38d04f621344708309061e04947f183890d8e1b144dc89af136a005c4de813b136e12940068298894b188485f896d101608743de8df9105104ee357883309962a142784017871a26d441688310c461ae44b6880b008a177411087bd0e263f9c4df8017027509ee3b588e1061e04947f182a1026a04ac252884b04f627dc35787530c4228da3a9c867149e4b9c31483910c364c2213dc125061e23843b5813502560a847f184a5109621241c486c70d8a2184006812510d609ec3a989f890c3049431090bf1eaa4c24409856b07221f8475188612496215c4f9486193e2215e35786ce9097212436386c51096289c50f89ef0ea73b7c26584f10d5e0fa450544a5894a212c3a9861b0c3a18a4514475391c64c22252c3090c461ae44b693091016204c40a8221072a0e5c39b87730fc21e344d485a7075a1294254875321e248cc0c188568ed72384187914d1fc60e343b589f5148628944dd818310c2292c85f880b0ee62cb47b14a8587d23b7c505cea90b861a123b5c38d229a04ac1878a85156e2cb48109309043a186c31186210ed52386187914d071a0e242dd88c111c22a5c0958a0691c30e341c485bb061e23044708a9b13d61abc5a8856b26061b3c5058391159d2d467aa8fe714152a6e0958a790d5e2a6c2d087e50f1a0e9c596c3910ea92a6e2b586cf26060e4454d8acf8c424c22470ca8f025627fa460c389229a2dac5a886af071223044708b6f1bd64df451ec61b0c5123861c48b6311c228de7aa80bb26110c3e1c6830f229a28f451b8a96947b0e24187914d147a28dc5b54a3d861e45340958a07146f4094409898d8fc21a9c2d089878ad61b2a2ddca8d16c204ac4fe430f9fc60e344d3869507120c3c4c38aa514d2130c6b48db10d6e08742eb85bb10162aa43de925d0bd9261e09a8b7b03061a5435b896990161dcc4b4430f9fc60e344d386950d6e202c3b9830f18e62a8c0c1896991c6391a187c6c70712049434a838d229a269c35b880b1fc60c3c1b285bb099613c447ecd13206e1902471c391049d14de2b59188861f1a5435b88130fc2202c3b9830f06861ac40fc837d0a6e391c79583911f1a064a29bc8e3154e2a9429b85a091c7060c5bd8f0d1429238630d83890c3a188477e8b8c916f087475648558d0219fc427c16b0245208614a8ef0903b01748b54819818a) (ReplayFast.packedGroup 6 0xe0c19142db85b62b2442e87f485b7060c3f987ed025628e200bc0bb001245347f1838d0d8e005c6098c83154e32340c1852318ea3c6409a84c30ebe1d94840873b0f8248ac0d184e3086202641e6847b0fa9005e7f1838d0176002400b8c89154a30442918c7305b6321403e8c5885b7005c7f1838d001232242918c7318222a9405d82198e9a256a00bc40b07d200241d48c7b09961b1c1c68017054230640c1893d1282453405d8c91043213c409281f9033e1ce439a873d05fe41d488787e5064a3d8c91985a10b4e177416d857105ea3d9210cc00907d2324403283a918f6192c63784cb071a005c60c8183127e250c7f180bb07ca0f7417f8661094212cc25c903d206e1914320829504320a6c33c92330066037c3bb81690fc237bc28f43e987520e342918c0f0012005c05d82ff0c7a198c50984a1025644a49a185a6802f005c55643a985420e241c680bb0752233c3fa43a989e616ec96687c30f7a1c9c3ee89fd1c220ea43e1873d0ece233c89483270ea62a321d4cded0f5e4b321c1d2c325990d1e0c1853c841b060c3eb419596f629a40c18b60824306540c98977024200bc06d840f0a3d02ee3d3914d1fc60e241c6800914ee2e045d88b71030602ec5d88bb711c60d1c3c387dd0752168c178870281770e242b580091fc62ec435386cf07222e0493d838916e20e3453b81830ee61f341c183850cda0a542a084310c8901966f58389001202ec1068b7100ca3f8c5d8818317024ba437442a383d2064a106c0090176083460c80651fc632240c186ab25ce0e447b187770d9648542b5843124750836151820d07d20c8c18286658b921c32228cf1119f10a8e10680091fc602ec2288c47187a200c1514451a2520fa63b082a38f0e1142106c06502563f8c00480bb148e28340c192e901d902ee05d806507d20a8c78882a300ca04ac09a838d0712148c99f885304190fa615180650176453433283e9026a04ac2918a0287d30fa44a6891504190fa631a852325760fa4486820c8ccb240c483820c8547019405d914d07120a8c5b5815b0fba1ef44ed90170a462d9a151c0651fc60e241518523102d0a8e1c4806501760a8c29181830a7a27647858b588a7b0e4c3b887d6817701948a68fe3071a0e241518635001a07e4291814d103202ec0628b6917562e245ad89e107263a7c1d387930f1503160628c43183e28143cf8bc4818b0c2489487610f0e0c7c29e807d018a2f6a29ecbfd08670e4c1d3431f86122fb4062c3931c7d02ee1c48c1116f63164219807d18e501960048fe3071a0e240328a9515b22a94537830905462a0c4dc85230726031471f4065801245341c680bb00ca0a8c56f4065871a00241c48065063e114697483a681770e241c6914d001202ec032870f153a2a2c1c983a7063f1e2c3f0815b9bd6168205dca9714e22b7c4dd8523159204c43fa4065951a29a4556830914d226cc96480178a462a8a004c0bb00ca1144004801725b6186c310862302b60c7a219c00d19090c7e77e8c8e852f1a9c1dd8e5b081d02ee7f1801708a2002414b831f22521d7c887908106124474332868f02ce060c1c180bb0a790a5e2288017001244a43b3881500ca45341c68433052e1ae2219c451002e002418fd1290ec2447434786e482b74aec51e406588a2002400b8fe3071a056c032911f08660c7a27cc88f0c96220a18fd1290ec21e1c53e83a70d5e44a43b287e1063d10ce89487610f0e1d943f0873b074e42dc1c88bdb0d5e082214ccbd70c962f32032cfe3071a056c0048017153e31640328a0e82b711440048309002e3f8c0ad843303060a62219d14d071a2ada0adc15b08a2005c00483091fc60a660b392d682b7114400b800922521d7c887830907060e44919908102b60a5435386cf0ad614fc21891b482b7453465c84510012005c8a691290ece20546c08cbb08a2005c00491290ebe443c8a68fe3071a2adc0ad81831965056e4109232801300248a68c2102b618843118c4b001a31220adc451229a0024609838d152e005c0ad8c490c961ae4685880b26121cdc27c81a505aa185c87690de82b711448a6800918263f8c621838d002e174c4898a9709e61ae46858a0710164c240ad87370ec21f3427c819f034a0b540e8909106463ddc7f080e50cda1dfc888822b086614ea004c451002e002414c8869177d0a661c6801708a2002454684f305420d0c14c8c170d2223dc35b880b10261cdc39287e10ea727f4333c17d02f2067c0d285a701d600ec98b845f0fb50a660048c0b0532003460a42998c464c0c2b5937c80130e34228801700121fdc1c8866725ae0c8c34782990ec9199e33383070d6e29e440986af053100262288017001213e61d689970f0e199c479400985e21d4c30d8009064e1d943f08d890b4d00263fb82d50bb21dac35b866706461d9439d87e1033e06944d485a10b4e074c242845f09f20024115476b9016204c39b87610fc206947bb85a708be08aa3a9c2f10d72204c3f0871b8b4e1c0e250866088b328043258a0888a311648a68fe30712005c22889db13c2278c4ee8183033e1cf439d87e50f161c6a228c389229a11445b58b610e061e243ef871b874e16841c8856b24511c0e1c4845116c2203481288c088a311648a68fe30712005c2288b7d17560edc0c190b716ba1cd439d86af2102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x308c61383a9183e130c2718c21025a2d8c6bd8a8f01520bfc4b1815b8c361972096c10f151e27fc457812d0d22455c0ad8c2489c7157c0158b631b5e27fa26dc183202e490472344d98baa1c4a1f4c01923da48b44be438185da0ff426d8e96821b1e9c08641cd8c8a0734321410d87d2325464c8c1b09c2328464e84c3193e04345ec86a90d2216f43268b150eaa1b2c1c8856b07020c240818b82894f1974271865a87031fbc8f787750862129c1c0410d8d2216f408643e989b2192c1f444e18c66138222ac0190cb6197495d91a30c82470c33c86cc87d30fa46548c5d1982130c22a8cbf2606485497384e10ad610c41c8861b0a7646ac45544558c9e2c7c22a85158c36400a22ac4c32602202c3b987bd0f9a1c4c22a853b0ad61b2c33c86a90c864dec5ee44e380321aa43aa91c30d9513867f7903f2429136e33d82f50d9513663258cb4897719e41fc44518d0a10ee00c917c883b3ea465543f98b061b2a120c447082907362e7886e827b427c2d340bd8032050c09e4071803202a41b582fb0602159c0e681cb072a12cc21f8e9880df04440b8406d84823ad2030c41b1f09009e2aa86c88047155c926401980de02f4491801906ee0dec476841d12a9006676a806f017a254c424885900460df403083f9024a04ac43f86a90d1602f44aa86910d6e2024405876100da24248908309043a00640ab8945041610ea00cc5650d161a4405e80270032253c2de82250dbe228425f838d20560fba036c0bd12aa1a4435b88130fc201c4036894d0a62132c058851e87f302f476a89530046255434886b710161d8442c91291211018676a80bd12a6008c4aa8859109236bc41e402380de216442480bd00e201b401180190d7e1af49ad806111da20f40a783071cb204c43af87650ed21f04966894b08a2057c4a4852509a60fe2228c69900e201b47ae834e8877193c740443587263b8480f436b871a4952059c0b300f501be99a89a1124602f421a806f00da0dac7a68391017a01c403783a726121e2430d880d0c2a1adc3488952886b23b405e841d934e2422030c5270a4601821fccdfd26a90fde2669026878f0f1c70b8f5920290fa63258c22878f0fdc20e8e0e8753193457f4011802230ba1cec3a11f190e5e22985cc872b024c431438389363df482843258112023c726431f8d0a0bd62a2849d078d0b6e81184f0852f380c75b418983a60e741bf877b0e56062213dc4c518e5092e26d84d90065091e31d935a843712ec330421987124bba104c4db0245060634591c68277173c2248648826f495c2e48514825304a466a864f169904a63268a5481a31934325861e80cb3e2c2cd4017871a005c4bf8064818b05fc07640bb88622672032c0090a6101062e8821a802f2b14325840b15c500261c6914d0012005c062804115be01944c6878a80cb238c1d34041a29a00247f180c501760104626845102562932020cfe3018a00240328cb71fc6031400480650176010409a80d1043a08e441f83d719f903460208065017600247f180c505fe1c1467e83d71ea21ef43ee871a80cb019405d8041026a0024062818301a21f0c3de87670fba42445e586af0b4208242b5839f07420a9a068c041017604d496640658176010409a80091fc6031421d873920ea1efc9668f19188d01060048fe3018a02ec0208cdf187a201400480c5147d010600b80091fc6031405d804100ca04a406841338c96333a094c3090256201471f839317fd03460688183148d034629e89fa80cb01042658017229a00241c68fe3018a02ec03284f30d8e0a8435781f901a204dc523886d14a621c451581831e220494099812909e203b41c88397072a1b3c14b856b0a263cbc13d813b1dce0fe40d083ad01ca1e6a09bc12b025f0b6c89440419fc603140048c47002e02ec27982a1141a04bc336830706160c345e586af02560b6c1938041026e1e2a020c12b05b60c9c48d891f074e0eb41c882d504121f743ef87370e46067c0d2817903020394020931722221dfc38b8247086a1b6209bc7250e761f84333412f8256246c1918e3f0eca1d84392873b0fc21e1c0cf81a5075a060407282d5184e3a8c2d0817d0ade01d486340c5802e02ec8a6838d0712148c10c80c5025e1a840fc814d026e04ac7498379049620145e1909105b71d84372424b9bda1ef43724137826e092c09a84c309c21f0c39e90b70d4627aa125c6a313e504de1838137068e280a09bc4c3026a4b1a097c0c5043245341c6838900ca148c350801701760a840fc814d05b604bc4db89b1137e26d426186990fea04dc17a87bb0f861da48878da90ece0d2c80f85bd1b22092c89b42f589861c4c6d983cd12b626f2097c30725922b34549869907261b941d38e3f0ec61dcc3c4878b025e407c3b687e1069616841258f831d7d0b6e16d86a315010b6e17a92c906120b6a17ac6a3135d0b6e53c875905b5031600b8fe3229a0e341c485230176031454a8309158e07e40a689b9026238fc749839306f22a0a062c389071a148c00b80bb229a3f8c0628c3703f2053440c831f05b70de474940c587120e34291814d017604d410c8017229a07e47f18e9306f21afc062895b079a230c7a842199fc645341c683890a4602ec16d8ad519ba310c659807d043233d216dc52305b62a5c61c813503f2053474983791d16) (ReplayFast.packedGroup 6 0x475c4218dcb0b4a1902424c23d246d211e1c7843c90871a242e18ea0907b186c8eb47599b0a0b221efc0330eb20f7c2f44833897212cc06f482f8d520e842c586ce8b4f169c64e482d9586193c5304821966e193c6624817a576186c25348078c9e33423f9c4cb0a3d1fbe26685570227063c089855089a7134c2c88e948fdb1a2c26686848c3f013427843638d060d8c28f4613828e187a2e5c6130c22127c2e547dd8d6214ba379c1ef01bd187e0a080328c2b0b5400545d982220dc22d1c6511d89135637984158b663bc21b9c4d506e50ebe2af802a87530fc41de904c80e31e9c03841cd85da0732086c69d0d9a364c0f7836f25761b340e682ed07d101c6086807114550196981820100c90dbe2c483ae80e304340388a2706de271c3258a1d12fe060410a8a250012288c20a8a2086df1934513410d86de0ea46308c27021a2e3c26c83910eaa1f72086c3a9198204341d48cc100e200ac2b18f9e87530dbc1d480710b46176430a892518162dcc095911d25b61a4430d861e8c2b1fb4298800903023d243258b831836201464c45d987520dbc0cc8c5d1972308c5c6861502561a9c09745a38752168c2ec904f0fdb1fbc3f68215205d1fbe127839110424c223f6c64d163a2c6420a8b1a8bb301c401585630aae168c1d485d90d4e093c36581cd03de0a6c08183a28bb3192c64d8c97082a32622d1c36f03320ea40fc85a317ba0ddc298839d1fc6308c0cc8cb50326060c79543a9900e0dbc03883a9171e309c09587ef0fd90ea61d488070bb20dbc03885210c9625fc60d8b830fe6325a403c0710aba00ac1d447f5a10e15021d4c3a90bb1187e3148c5e8bb301c4290836f0332176430ac7f518451766038855d0056201a1b7c8170c2a0dbc55e8ab9153e22c4440861f083b1074984436f80e23e441b785a30c9a2c2459089a715fd168e62e8cc1134e308a1b7c0711f220dbc3268b0915e62c845738b1d15fe1aa437287550ec20e4489085d926110dbe62e8cc117ba32e45c68b1f18461aa437287612242168c155836e90434aec30d86a7049e1974324c6cb0c92196a30ac07105b62ae4326864b0c2a2aba40bc817157219343258a5912fe2aba40bc0710d16082c40b83a9875240ba1c0c6cd0d960e040e6481780e21a2c1058807963e193c1d48c9c8a07060c28147ef82fe060c3f78cb6900713147e247f599822ae46578a27171a1fce3498f0e8fdf133445247df824605d4019453b8b1e14ea3eecc2718c20e4c5ef47db8da2078415346d38d4a1b4a3eac1df02e51efe06580db03e90d7e1af82888f5f165c06f479f8f3e1ebc229844f1cd51ebe7f4845d1cdd1e7e7388ffb08ae3faa3c9c4f1099614c223fc393212a11fa3c2cdb906d50a2e147828b01f2410a3bfced11b9d0b6e2b2868b215d006600c82da872b00641ca424b8032092a14bc019052d1dee00c8d9881830064060437380320dca129c01904a51dae00c90e8800b006400245a580321692384c0190e111d6600c899e8ea7006478f474d803236323a0c0191db514b600c852c8e4f0064767472380323ac238ec0191d511c6e00c8e648e1b00648af470380324a8a374c01925011b7e00c87408d7b006447f46998032489a0f9c01903e51a3e00c922c8ccf006490c46498032470a06fc01901bd00ce00c80328c770064811461f8c3618743148aba8c2b043c2aa8a588bab09e433044378b9e381220ace150fbe1a4c91740718f4e01c2120c13501a5085600c92bb0886085412085cd086e0a6c47f908b082917362218215271a0ff433c85bb85da1b32120c01901ba032c06d82408a9b1b44365867b0cf21aa42a6926d0c85169e3278b1e8b471b4436583910d524a3c5ee453b8d4e1c72038c0711fc612ee29483f98b060fe425d86d10cf61aa4321926d114913660959360895b0e9414a82f125e910761c886cc875f006496784b70b1625f2187c63d1c3101c63d38070825b19f434083130d9a41cc321410d8c9a2c82038c071195204343268b16821b01c462b8c1d021a15bc5588ca5030632ac4bf8ca70aaa2e140768e0d0722093c6514071825a14ec03883af083a12b43268a59163a060c187856b0ada1b2c3538b18895b32e455c8183061e15ac2b69189195d0ebe03883af083b32d43268b1a875f0434038853b075e043c3268b2115ce36bc4e343af803225446608cb9075e32bc353865f049e1b2c0f7856b1b3219743308633094232fc3488de8875f130c814856d1016204c3de87cd0fc21c4c1e684ac80e314ec096810d00e215542b783af196e2e246bd8ab4875f006495d8571075e0bfc33084b908c6191432091a3053619e438481ef0d990ebe364800909b22e3c65e841d157a0ebc65844d989b2060c2d18d7b061e15b45c345a397163f244b944d9898629ac55983090d2640a440587bd09b220022b8c019257619c433982ff0d9a1b2c32187c90cc207bc17691488adf00641c6903305fe4b0497a86730ce21b343e4829b0cc21e14365455587121a3417f8661040e3c8a038ccb51982317465c8555171a35ec4b98ab9024a159c1c680a900e20bfc0e582c9043a05fc14a88908aab043c55c8183061e15ac2b68caf0d4e1b3c1c8928f02062f7229dc10d07530064967855f096e19841d4858b0b123662271c5c91e090ea62dc86d10d961aa494c412d821a)) (q (ReplayFast.packedGroup 6 0x64c0f381e90d9d0cee506839313f5034619d855501a10cee06881030d1a0e2419d8e9b046a00ac17f8fe50cc20b3414d8e070b560e8c368433b81a20e2411a833b05fe230c330433b81a2040c1c48235067e19f434083398d9a190c7cb86ca853b472436540d192ee0342145c3e10c2509be9798356849320cc23a421b84ca43720f6c66104de196a079c2490065003e48480950876003c01940d181e61ac434686a910964aec36686cb074203442ea868f10660d9429840d1a576034407983110d1a491c88181ed028e05040f541ed8d521b341d086cb2576212c175829f0c8a127406f877b043614aa079c0f30baa08ec11792bb01a21a340f6828b0c760a740c084b3066e1a9c12782c31d2e40dc322429d86ca183a145c0d101e61754358828b096e14aa145c22f0d1a0d9425d41ed845e1a341fc85cd03da0cdc36482090c86191433c85430d9508262ea929d20e6032475286d083db17341fc8fe3025a175411d92bb06761b1c1c5854d089207b410485490c8a21741fe40f3a5760344346812d067a440c19c86c707ce051c0a08909087616cc320829d0e8e0a2c22380f30cb213bc23e47478b66111c17e8ed700620a9a223c6610ffe0a2214ed2bb028e050421d864112121fbc2a684470c26165414e877b01be198407d828887cf1f74353824f10ce0d9436582e1074637541f3874686db0db41c086610cf23b5c32144b3896e12cc3f686430cf21b347cc86ca8fdb4a74839871b81b2166c36844bb8baa12ec38d860f87020db433c88ab0c86111494e80d90c1e41cc368471b896e14a21b6c38104e2467a153c86f08961b4406d82a684b71aa41cf825b06d91126117824b08921c6a30cc43b0066363c32041eb8d5210ec34281eb04ae18ea20ad2bf0fd90cae394818a85b71a942e4930325ce10548a6858b0c320e8c82882ed23810346068887d05b60caa43ec68d07f2157436489af06660e0433d867909e2190c32089d10e473b5c766432b86ee4aec06886b10d1a21f429886a7049e132c1b2832b10ce1b2c74b81750e46064c1ac8123121121f67f185308657132c346832b0282051c43e48af8e961b4a29dc5570a7521f621d8d6486cb1a9c7f1838081a340441bb92bb06ae0fe4805914d135e01c4068908f02861adc40588210f7a21f2068c86102861acc40580d11042192c5488c2d115e2802068c7bd0286034413d89b10b7a0d945e98a7b179e405c4f649b1990e31e450c901715550346068864b0c9a0e4c57a49af896e4dc46cd492b84fa24aa23fcb0713ae11fc59e49a194a2301c628847f19e1267e325864d165103460689309133909361268ccc933b192c3268b0a8fdb10ec3f640619ae640242128060931b0e24166497da0a248524bdd2571156254a41ac23d106a1a0419e4977847a1c12149c6391b96424c82182928e8f1d1c3ff847c92e7193c4eb49638c962942350cdbb0d423db24b0c633046a2252410c8210c96193459145a7a05e169a1eac3d512c6339a455c5cf0c810a4e14988ab051d22ce4b088b292c70f4c1eb8cd487ab0f541eb8cc68bab175432d4341a57e25441a0495b8d3e42a24aac64d13ad1a8620d8f6e8a5714ac29986a12151254e207925701ba417a4a8c02f0aae1126224818e8fdf11243f7458d888e16324a7c64f19ad25363b5864092972d144a4c64d19f9251667083d319a124fe1ea83d7198524964928da686e7236c1b98032927b00bc1f849259e4a109478d490d921a3742281c9d7168a2bf45838b49167a140c531492380ba0fba27ecffd09fa038c738491b923617d42fb8ff892373ebc2f98fb892274144258490d9f5e107c7d949098c86191404b843a909b016c426490780b60fc247fc4631de5220e31e85288c233f547e9841b1bcd164601780210295000601c803700010f1e2c883c684cf099c30844b1896223fc9d28df68407080c4418fca920749bc6c948ffa69a105c6f843e780b60f9c017814a91fb156c48c48f3896e0dbc2dc48ed8d521b3a2e5c6a904be4c0c31985ca8b8f2f3c6ee8a7b0d6604d440587bd179e42c45e8401982ae0f8c2e3824300310b2e04a809105960b22051d00d0d7a028c06f48e381d601ea470c4c51b5123663bd8660919f269c5b6427b9cee09ea461c261059923063258c62916f049485e47af8b321eba44ac2ff112922ae1738262914b08f441448a196560b3244ac2c5059a4074595488f87c620a21b1c67d06c51be625b9040864b022c19244cf899e1be2441c2d31ebd139624b84e491031a547b341538ab2054a003c1d5000d1d0696f87408c5f18bc45b8d6890ff27dc0958a8690fb0f4c6fa871319d91c8e341832b0e4507260f981c889a31a0c26884cf0e360cf2391c6f90e450d06309871b06811c8e189861302ea1c8a438c15f1dea423213dc27b18e121b635b899710160bc439b8da1059921ae349869517ed21a6169911690cf16648c448638d2a1a4460247b3a24236445e4406d871201b20a1c6910f6502f60a1823b045e02f20a1c38b22060d040a18722817b0e2c05e872306751ece349869517f11d663ac82c48b2336543d98e010846382a2a8c0f51b09152e26585570a9615443f685912415201e4038b4690c3188c038485d81923a9242cc695060e4b6242ac0d91bad214e1c68918909b045c0a5484b873e1d52421c5c3246e) (ReplayFast.packedGroup 6 0x212c95d86c90d9a07b436583a1056a081c38443b78d160ed600486c886f70a34354864b0442205c1bd838ba57e1aa440b884b0d9a12441c883a10d7a037c33080f5058e0a5475791b0871314ec2c7842b115e19921bdcc2f0d9a15347f183910ad60dcc615437798d21aa436486cb001215ac7b98c6486a7205c1a98aa086e71a4c3714141871e1aa40a0436d8c960db4146437184420a34120c347108d088603382410c960a3440b822106da1aa4366839104c24c24631436d902e2dd41a9c6a908390886326881715422b045488a6d0d520c2436686b912da1b2c1c8880b102608842b582f90ee61f842cf8a5d23610906325828d0e0a19341b6824106a60dc21a3c6a9105e4aec1a34353902e09844ac835286e323341a9424195d22c044108241229a2c921b6c4f906a6296a1abc12b25b50d4e354882f068f212c1f486ca82831a2c7a4838080df019c5ab8141178201bc184835317d107b60f68642865f15ac1c886d2851b192c146861b257618741978695068e35bc32e434786ae31b2197c62917d10a36197864b00ce0cf4326828d0d2a1ad440588110ec21e946c88347051a1a5435a88150f1a204c3f0810f035a30ba1a3c92916160bfc1ab866118da128462a85dd203231941a0cfe303250a363268be511e22bd417f83570cc22fa4250828d1b010cf65ba8b57172a1a5419bc6b5102620543f0878d021d0cce5368b930b060944011817f024a067a197c70510c2019c32583f9229a138419782ff0cc21c14038814300ce1ad4405881110121d843b987a5041a0ccc89085dd0942019c358837d085e01cc1448751203a0ed43224333978230cc6168803185508365ba8b5714da2d941068b92865f1c141c7843d065d0cc61768642865f1934325902f10422c94196c3d72731096e4d6825b10410ca62668950863f157c47943158d163782189c69b10e10c4626787de839315840e4430f8332206217dca8717e209045fb42eb9532098461d42e1927e2512126c24d0c9a39ca16cc64b1042193c5788d7b14c10b261c688fc854f1c4c8358ba704c22b4214ec2f50c810a4e1b980330d06102428f416b86ea05ac298428b9d662cd2130c13504b74bec41386b2847b0e448d8423b88f216e421f858b01bd08d616c9136845f192c3268af4843307643054209869a1c8c91f4207818e377a0f6c5cf054e19120e6d2570c89070e7788e970da5064e353824f03d60734365414781920bec1768759059211c433041418d0219f40f5829b0c8504b65e88f69177d043e7bd85a08207191432086790475033e058825080cf019c979835700cd02f6778930325ce0a6c1fe406f8d4a1724981831f2429019e1878067021e02f2033c0bd020601bc11a83891e420bfc033868108920b32037c0bd0206033c188825b00de0e7432f80d1a57620cc46c406f81a2040c06780bd0622096c35492bb0d9a0e8441981ed00de0dc2068c103019e0c4412d80bd248e1734068839d257620cc2ea40d1819e040c923822f041202f2067c103040e3f8c06786a704764534346824f03d6191436582e101920bf433088ff0d920cdc22340cf81a2040c41a80cf040e1a9c05e868d0302132c0968141028e0cb40e18d64825b081c353853b0326040c35392bb025a0dec28986ca841312cc2ea420781a2040c10482610c9a081a104c0bd047a08fc149420788fe2c4a081c0bd0d1a040c11a838905fe0b341038660820702f40818331041206048a685328413040c198827704fa08f41bb80bd01a21a343e786c90ab20822081c2191fc603441bb87050206033e1a3864d019d08ee2dd81ea84331c141bb80bd01a226bc2e6820984c21934281410386ee02f434681030d4e14ec265818103260ca4199868502ea184c0e1d2bb0ba21862081c70510fa14c2067cafd160e298c59c8b1313ae2d141c984da817b0864067838b03861a3495d933d017a00c4081812d0412440a081c38b020625848014219a016033a0f5c29d0d99052e33f85cf07de13c2067c0cf04320c540f5814b00a608ec19681ce847704b40674219819e070c10c812c83d7033c18a83130d06070c0f58341071204b20f5c30f019e0c440e181eb065e0cb444a81eb01a2033c1888125076e0c4c145812883d7034406783130cfa070c10c83e7069a04a2067c30f01a2070c79080cf025208f44528f270679033e06781c31e4203444bb81eb0282051c20a869d025107ae4bb80cf099a25440e1833d004608ec1f740cf8d1a033c1f0859103863c84175836c819f0f840e18f210d1a05040a380cf116607aa067c3e1028e050434684d10d3a13a4342843b019e4212268c0d103863c844bb812887c3070c790833d061e08f41f0437b867a08ec117868d09a2048c30c4209870208242aa41c386f6070c801468f90ce1dea309c12306b30d64365460f84e2196a23fc47f15f9155633c864286f70dec0688129038621221a3c34719210ff62c583a2868f33f45718c51068e301a19fc1e10d9d09864d08c9083870a0c13e83fd131a098419f81c300550986141827d07fa263419f82610cc10cfe141827d07fa26341c4833f0cfa00ac33085ab0d9512ee19d8a1a889319841da8640851722941458f2687fb03441bd827d0e0a04a21f3d0730d990f860688128876f2264490890112860edc4c841e78c8619142e7844a8327))) (q (q (ReplayFast.packedGroup 6 0xdcc28e90670f920a7c127871a89c3134431c820f048a007402c805509c2071414f80d907f2065a270c5b70ba9136e4cf880689af47c432d44d185661972238c4710832109c6df44bf81924a72122c20f00ce0912259c0550bfa4cf42a844918192031c1d1448f8902113c407417b882e05ea23fc78f057911ee38a879709f6123c837839888c7118c36444719ef210846de4459840e3a92223c01d127910ee6c7844a886703248e6442f85d24212215ce6d1ae2106c735441d9d86361c20d8ec081af035c0a4871d0bb10dbe33d836e882b00b400e824488133ebc2478fb487fb3b1c76084171d850fa682181ff0c3d0f9e31686c087c31a1c81943df879221ba199c31906650e2e34486a90d9a0d34365923f07423a5c24e85450b35095e3158256847f18e46e5823f07bd0e2631c884286ef1aa4366907306990dce2e1938c852f17a42f5805d052d0dc6674813515c9095e3568ef10b6620aa10bc38d1bf5010618b825720a6085c020433787ae0cda1b7c67f0d06168a19bc3fb0d2e261c7b0425f8d5a097c19b436da0a2164c23d435b896a198219ec6a907010ce621f905e866f18cc415433389ae213a17dc6a910961b3432d827b874220ca0f9c6610d9a1b2c0f7883283db01bc2b781ed096e01bc2b386b10b9a040c81b81f30d8a08ec8088d070a6213c412786a7027e3a5c484423b8cf619fc19c41f38d92229c339833883db09ec03786b10ba607b204bc1f1012d07b6033837d259e159c330914d00e2196c17e8303050a07b4081843f08d207cc11d427b8d6209ea145c03f10d109ee1208530812f06f49708097087e2362120c6610cbe4aec34742218ace029c43a41ed922642220e1c1c30a1e138a0a1c1432085065631d8450828703ec6db406f80ce01ba096c3cd0bbd01be110806f03da15c413d82a7032a04b4037821500ca050c19b828a825b01bc10a827b0ae20a9c032814305161ad440987e110161f343b082410ac604b41838fd70bae200417f84bf0cc21284230859f0ad6468a096cbd3025a29ea145c1431d160a2c35a880905f606b46218c3f1006312a17dcbc718062fd42de8f4a8517304c5ea8aa71906322c63f81830b7a1314337907b0fa215ac2a0843123450656037821503da09ec2b882a700ca050c145833703290a9e004824f10ce1b240a383a2832b2dec5a9819516c21a5470686b512d22de2145cbab16ba29c45be8b6b0d2a060c35a907d0fad09ee18f836f096e1b4494c866084831ad4404880b04f609042e38fd70bba175c1ad424198f23f145e741ed80de090416c806f042a174c038864d0d72202c3de82fb03da3f5c34a85d300e21ae440587bd05f64aec2ee85d7051636c419982a716622cca199c6a70cbe219c365856b1bd2128446c42fb95d6390457642d9908e09968a687dc84830e3c0c042218c4608362e9807083db295c1308af680df019c0a0821d0c9607b403786231ad22f62037c141043a3f5c0a0821d0c9a29fc57a8d7b17c21a2c03741ed8c9608340f6864b067907b632581ed041b188c5c141ed8c960504106863303d908365ab86950d6a202c3f38141043a2e642de85df079a202c3b9873717060f5c5c8820d0a6a0cca0f6d173242a17241328e82832701648ce81488283019c3828221004e2e5c0a080270e0a088440b8ac318620d5c5194141804e1c141108ac3172e2f9c4408a32804f019c3828221004e064c120881706ee0db41b9814105b21a4c3e586b51016204c40a87730fc21e3417d83710d52212c1c586cd03da0e4441142d984421c1462086a91af61b3466d8391071603b40c18cec82831c140c9814105b10dce40b8adb15a61aa436686cb072215ac1b9436d84421c141b6838886ef2aa46408b7f182a1a4c18482999e1a285a120c193004e193c12083470531096e095819e8327019c12d802703261c14110886b06ee1ada1c4d02917510dde40988150fc21e34175843306e10db640a878d10261f841b64371821e31221b6c10f17650bae0878c0083270bac12d80270326145442341938e0a088443581930d6a202c3b987cd06da1c1411089a716da220422c436d96be2fdc5e483f906122ff426281830c0a15020c9c70504422a1c0c981ad15310bee0878ce085d7009c327825b05321454382822110d61ad440a878d05f610cc1758b6c85f72d7c17d8bc885330884382882d10422bc43e58b3a84b71c141108aa90532019c5bf8881142d009e03380270d160d04357838907024aec35780090d16197c1ce86c90d961af416685ab0cc1064e1108705105a0bfc8b98ab90c422b82013c2210e0a1ac451d814d0326205c1be87830e0a088451d814d0d62064c40b837d1a3a0db41b8864f04b60ddc004802686ef274c59b885915f5096e5af8af10d2a002443641938d6214cc0c9864f068e096a0c9c7050442053451d86b106fa1e0c0a68705044228ec327825b00121ac41be8d1d004f009c0c9425b8e0a088412d8af086e329cc4de8daf15950db6033870504422dfc5548a17025622045eb881725b630521a9c009071d0a361d0877a8443019c325837104420a341b6814106a60ddc2ab86a907c20f9c354884b0d9a07b41c882950ee246c21f3c4e10d9a30cc1c88fcc87c3303463384e10d9a060c63683911ec60dee83e8d8086ef0884345864b051a0ddc1bd83b70d52) (ReplayFast.packedGroup 6 0x3eb472e80e709423d4c6a081df026e3d140b9817103ca3aac1a1802d1e6e00fc07b819b000e3ebc0348151121a12e40c881c70a6216bc7da81d50d960da47d5809b018d071e0ef8171005e00740b986bb0ca21fc42f0852707e1064609b8f5303be05cc0c4c8171f6d05468bf8f52800f3d4c09b8f451d5639740f28f370336077c0b88105002a3eb48d990511f6a001c7d8409b85ca026a09bc0431ea645343f840fd83be030c0fa404f9ba200dc02d84f309420efc1e083bd0776189c7d88faf121a3f0c8304043802a3eb47a9917f0085012607390790139010e00a8fad05220a242f3805d1ba201240338e5d1ea6030c6a082ef1d5605dc78081df00863ebc241804f089a114c15283ee809f00dc87086ed220e039c04e8825033216740fb40438776154428b84e3008501262508f530186350473c81ff1ba2243414483bb103a139c2778eab02ee3c042a885170085005672e80e708ba005421284231ba23edc13f82851f263e9c15486170dfe3ee43ae82d705ed005672e80151ba2117407380f72506071a021c6030821005672e84d9009e01347c98eab01fa3edc2ed845d008603dc09b87430f2a012400a83da826f11740738f530df61ed43a284ab0332066c2ce80b91e6d03fe33a8f0081fb11741428fa70c2e1c043dc84ff1f7103de2438fb8802b0054098822c818f3e9416f80c68137022414f82a11f72026c171910081e341447d840e180ce053a065c6810cfa13bc42640c786fe022c2ba818881873d4c09b80cb018e032434c80fd1cba3e9c10880c30df6031c06480cb0d32397407b8dd1006e03c407f8fb301c248141cb809f1f5a3ec4226931e8187054475580c70192032c34c8e5d01ee37440618137075a1bbc36e81771e0215441228fae82a303c40618fb503223cdc0ea80c70192032c34c8e5d011203dc6e8803701fa3e9c07f8fb301863ed424283ad095a13f2078c53503b614ec79b80f11cba066c7a98eab01ee03f40a880590511054609b853503b614ec79b80f11cba066c7558115018609440a8453b83b6066409b80c72415076e07f8fb301863ed409b83ad01c203c472e80891ea603dc07e8dd11f4e018c01b82451f5e076c2a88f010a763bb479b854d0aaa026c7d586150ded14ee29d872c8aab03f47d380f71ba204dc1d6874b0a9a069c36a81771d55154608d85170ce9076e06182451f5e3ed409b81d503b2076c79b8f011f560d8493942a5877a3ec2108c2a105520a947c98fa504220a7a2a6c1370cfa1a0c0648d4105420a947758fa482a306640338150826f04dc061c0ff0186032c0648f530e06198209bc0ff1f66032c06380c91f6a12147a980f70d32374472e8137075a03fc7d980e125061b5a09bc2451f5e031c06480cb01fe3ecc7a986991cba3504229845d1f623eb409b9222848b031c06480cb01fe3ed47a986991cba03dc6e8803701fa3e9c1d6854d1f720b5c4518fb308ba3eb47d382a105520a947c98fa500ba09122a6c0ff1f663d4c07b8dd101fa3e9c2428fb905ae1ff48cd87b6848b4634122453d895a3e9a29dc6ef0dad12b616b8fb8875b12b4065853b075a3eb481d92230be2145c780853d1f4e03f47a9453d8a7a3974078c0f11ea514f607f8fb31f720b5c7da848701c202248a79314875b03fc7d98425075a374229dc0ff1f6612b406585090a1e3eb420684250042374426cd0451ea512b607f890d075b03dc7a940ff81fe3d4a1d5c5131e010dc610e8704847f087430441238f7e0b441ca91750245033e39c873b20ea1e2c1d68326818b18e48eb40bb98a608fc2a880cf06e2156c67f856519d2130c6498067177a08fc29d8c090726031466b864b1a0a0d04679923f0ada0eac05d43719926019c5de823f019e14ec6048393018a335c1c689190a99033e649853b18120e4c0338bbd15ca12b4681853d074e05fc0c187870f1633fc3b087e12252033c1b844ad89b208fa062c0c5024a44a43af8761221e1e1c25691b0818b159c054838d018a072a29dc75507221aa411f8c9309b2340c85086ca847f2d3c29d8b4f129e26ac11f8639005a061c14f834c8aa3340c26cc4d90722324c62983930eaa302226cc4d918a615442b0820b2016214c5de8d0505fe33a47cd91290ebe443c8d8829525ea3e722a8c4d90aa233a226cc68b18a6019c5de820b09b115465728067177a314c09a8f190ebe1d9488787c11ec605fc0c18cff0b0242c467944d999262b9426c8a528a9b192c682453b8c9a341228ac54910dd140e24c86f289f319fc340812289d313bc77444e389ce0fc2270c08d239d0eb615583ac87cf1a7c1f342678b8218b434f8266897f04c437283238ec21ef4191866d1b6912e61068caf069a0834657863909a21c121efc5c912fa24da169c1070bfd0ab64e1864f13bd0006000807a823f1a14829811f0b490886368849d0c72475c32d865d263e16543a0420f80d2023c24490fe80ab183c22a4035841e41cc11084e1041e01542ad803512321b4428e8661097e3a9202ac221055a00d6122805500ba00d2156d23f07be1b4201ac4d10c7209e43198245004200d48f88660806b134431c8245006a09f4134827f04f208840cc85a725e210ac30882d3055a445a110c4e1041e138c122801d00ba016402a822109721ec414f80d9032e3a22271c56709c2134410789190bc6)) (q (ReplayFast.packedGroup 6 0xfc2db8531002a1e02028c08900163eb40158eab000e016c7808107031a3ed40ec80510a5a0b3c8288faf08120e6427d871f0f361e8407180e5237e37447d38419050a3eda028c05b1e0206347da802b1d56041c0058fad000e3ecc02880f1a0a23eba028c4170906004e1cc84fb0e3e1e848df400b80563aac00380511cba002c8288faf00263ecc01f80e703363d4c79b917f1ba2243400086eb00b63c0423d818d1f69016e08c867480a3015c0618469015a4adc1de8f9107d901260248f5303ba43ca024c3c30936416492b80c309ca119472e80e301ca37447d38285105500fe7d9802b1d5600fc061805b01e201447d7804903fe3eb2024c48300910146073802b1d5600fc003850f0a2e3ed478080c7020e1c5c88390cb0e8a027409c8fad089a137402891a481e3016c7d980e700563aac01f809901e23ebc8288fb108a6120404e86f70e021e3c3dc84af02a216748288fb11f66001c7d68477057a14d40848fb50ada28ba084d271093e08042cd40f19f6600ac755803f090603c47d6804988ba105c02440f182a2016e7d9802b1d5600fc0038dd100b6117c088405b9f66001c6e8873f1f5a039c486842900b614247db8fb11e863ed494584530df61c0438c87b9095e167406380e19cfe18c429840c780563aac00384f30a2e3f6c780400b89e600ac75580070186002c02d8a490a2e3ed478081d91d92415437886dd03fe3742005c00b1f66004e24a846108023d4a005c00b02a23742005c0e7018e3ebc241802b1d5600fc1de84f3000e207c03d87110e5e1bac37686f50f2e441c3dc83ff0026038478085131f6a002c79b81d50336042498e809d0daa137429a844d0542379410483ea801713cc1de8faf018e039c003802b1d5600fc03d86f50f72120c375879707fe004c0708f010a263ed42868ed11f5e120c279800700563aac01f80e700f61bac3cb840300d202247dc891b1f6e03c47d582e3001503c66a091b90bc201c2070c007103e4154241854f07323cdc7da90e50a29031e25080c303fe243202dca4901863ed406381ff00b5031e1de849b20b2495c82880c31a82031c81f83830a6a172408f80e11f6612f4442852107d50386279802b1d56001c06184850a2e3c0410c84a901563d4c72e81a92441031e82884f3093611842348fb31cba039c24280ab015f145c78040ab811200ac75580070186041c0ec879b059e0e547a9405b9ba2292482884f300563aac01c80071e6e016c226846108d23ecc0858e5d01ce3c040cd80e10139016e92b85c9207e09441f5862b24a1013e06191ad1d4a3d3a01ec539263900de7de9143091d00ae01b803d1a8202bc015804f1f5a016c27783bb018e45a478a81150abe0db47f685c111b5013e01e8191015e030c40d8dd1009e12142408fb514923ec2015c03d032200f4061803704b2157c05784a1005614842778472805700f4061803704b2157c055802b029902be061803d103637442ce8faf015e3ecc486848301d6013c7d684ef01e2113425581810f6903c60278fad01d600dc01e859d000e030c9108f151cba0ef436e8fb10dea114c8c340af831200f2027c037007a167400381371f7a450c40740379a8200f401b8e5d0186014c02780371cba00f40e08d412055013e10580ae806f3d4c0dc8dd1006e06dc7d6805b033200f400381a703e23cdc0788f0121a63d142db8fb3009e042c088844d24d1042e28b890c81e316dc08581d11ba2038c0318089000e3ecc0e38715030a058c241848109e603c47d741c79f66374401b80e3000e1bdc375928b013a1b747d8844d121a0ef49349050830b074400387150e521f8c86d8185059e0e6c0ddc34307463eaa0dcc1b702a23eb20dbc03d0332001c061881b1ba21cfc0c8cfb3031316dc7a941118dba038c89a40e1a42e153a026c111009a03820c0cdd1000e460209bc0c3089a117412c8e5c807b00f429540cd8186113422b8e0708661dac7d840c780ce351a01ec0c71f6603340638fb309de3eb409b84dd000e030c40d8dd1007a3ef43768791041a0f6a09bc0c3084a206c6e840cd89de116c7d640c78186031c25e8ea50cbe364c29840cb9fa21b72063cf53030206e40fc40079ea6001c7d985b703f23d4c6a081bb1ea6001c7d980c71ba23aac0bb86fd1e01031e0038fb300db3d4c81c87ff0b6e1e0400a80439ada14ca00ac5b70a5642a433d8f5a800f030c0218f5300da07d4003917b002a3ebc7a981df1e02078c7da84fb0086001c2508dd1121a05dc755825d0ede0ebc0a68521097101b602181f91ea5010e0038f53037a06fc0214015800e45ec00384a11ea635046e8801500da3aac12e876f018e414423583b4818f09743fd847480db3d4c6e881771e02077c28b80151f5a154433a802f00d9026e36f829080db35040b9836f084a10442f78070802b001c7a980c31a82005475581771e02077c28b855102e60dbc73f8603031100561dd81b70ede07d406d922309de032c483850b029a181c03640079a8200547d680071e02026c06680db018e37440bb8eab00b613bc09b83bb2446241c82c840f0a161704129811709d104de00380c71e023d4c04d81e103c63ed42508faf121a13ec91484b8818f3d4c00a917f1f59026e00a8fad000e3c047a980c31a8207fc6e881771d5606ec0fa40439a821b22003c043002a) (ReplayFast.packedGroup 6 0x288a005c01309e60d247d98013093e3ed478081d9002a37440758fb901b6037403180011f62023c0158eab000e002c37586ef0e2a46540dd82d2801700546e880eb00563aac01c800700f1000e0158eab002a374401c8013000e00f47d980eb000614247da90cf018d000e001801301c2002a001c013077600fc0238e7f00061032023c03f007a00048268521007e157c0098f531a82015c8b491fd1ea636b40048918807f167400a8dd1007a3ecc07580011f62004c01f849f1f6a012405f8046809300f47d980011f62114c72e80570101011e0038a2e807f004c00583bb081a40ec290881d110a0faa01ec013018600f40c491ac807b004c226803d23ba3c0201ecd410186004c0248e5d092e00047d8800b1f72123400a8dd11ea600f47da85b1010900f600a8dd101c600ac7558039000e07640558ec91e6e1c5c0cd8fc0801700546e8801300023ec40158eab0186350401f8fb3092e0d240238f0100923974071800b1f6a122c0ec80c701561c5c79b872b0079012623780570159011e8ee8012807f3edc00a8dd1002610a425c80af000e00546e88fb7085200ac755803901d601ec37587150dde128495d80131ea6030c764854f03b23cdc7da849f00a20e5200ac06d1ea600040158eab000e030c8bf904522f6007472e879f08ee019c01f89df0332066c09a8f37145a07741fb822907d1004e00a8f530dfa004a00ac0151f5e00047d8802b1d56001c7d9804f09921e8437a80471ba200e44714047808e066401f8048809f011c7a98199007e39740de81bf035224343709044808f3d4c07e8012802b00542798f53002600ac06186750052047408d8122802b13cc7a9801303be00047d8802b1d56001c0cc80151ba200e404e805b1e6e011c2d785b71f6a3ecc48681d50a7203ac27b40479ea6030c0fe401589e63d4c00981df018637140b840139f5e3d4c0618f010026011c27984fb1f6a43140cc917b1ea645fc01580151cb9011e02780011f623ebc1d98489012200047d88faf1e02013c02383b309121014009802b1d56041c034808f000e05942a78fbf06863cdc7d5891b1f6e09fc7c9804508721eac36d820524da3e92023c0011f620ecc244879880273c047d780011f6200ac75580071ba200e4023801301661322009c047002600ac7558dd1009e3c0408380011f623ebc1d984891ea6001c48684211f6e16dc0428fb5073202463d48716810b3d4c00380c31a8202dc237846d0d92026c72e80e3118e3cdc0d581fa808f004c6e8804f1e0200047d88faf09123d4c27984fb1f6a011c48683fb0842412c7db853501361c2c3d68fb8808f00ac755803900023ec47d78489000e011c7d980eb2509011e7d78f5300023ec4003904b010a14d4237870b1cba1eac37786dc802700ac7558dd10072013c780810700023ec47d784891ea6001c7d692f10026011c7da84f301223ecc82585350e161eac377807e812300047d880071f7a03ac37a87b9123902167a980c3016d013e0158eab1e02041c0008fb11f5e12247a980071a8211340608fb3009e3eb422b8e5d012202146e892f100263ed424c85b10cce011c279904909663752023c047237e02ce3ce87a120aa1bd40598ec8810b02147a9404f9e0203047d9844d1f5e3d4c0728e5d009e033205bc5b11d49013e071802b1d56041c0008fb109123d4c0478007018616dc752804f1f6a032c0ec8421016e1e6a072cf0101823ecc7a98d4123fa194a060c44d00023ec47a980c308a6113c72e8fad00ae15fc95b851103323cdc06080eb019b45fc6e840c183a23ebc0008fb101821c641078fb905ae0b747d382b71f490306250802b1d56041c0008fb11f5e12240348f53011e001c1cc8fb503c645fc6e8890d007201ec0c286ea817f031c38f87b9208d02b68d680ad0bfa3a6a05cc6310a5102de7db809b8cb214f204cc20d07b1002e287849f0b5a12f4206927102121564312895b0a5100067a980011cba002c24a84650801002e7d98099001603c2028c0d91f66374407580630186026c7d581d7052203dc38690f71f49002e003800b1f5a01446e88fbd0dea1ee437780eb00c602640008e5d018602dc780867500b6077c0b9801d1e6e022c05c81d503a63ed47d5839f018102e6241800b1f5a43fc7dc84e105ae3e940bd8fa7089a4aa205bc48301320274003800b1f5a01446e88fbd0dd61c5437780eb00c6030c1cc8fb50b5e02dc0608f37059e022c0e890fe813b00ac7558105020e03fa04cc00b1f5a001c04c86eb1f7a01446e8409989e6002c7d687970e2a1c1c7d7850f018e3ed2028c001009345ec72e400180163eb40158eab00a213cc00080491f5e02647d9803f01ce11743838483082e06640cd90fb1e6e1ed41b380b8813312542db84011afa14aa024c09901ce01247d9409980a2145c780850f1f6a126c279802b1d5602740cc819b0f023cdc7d984850155000602884f3013202240158eab000e030c6e880e3019a066c79b80010936143c28b83951f6a3c04167810703b21e6c2498fb880033744279800b1f5a00ac75580071f5e4bc400086eb0f2e1c548df80bf08123b241d540cd9ba2038c0158eab00163eb40238007007e16dc04e92f1019a044204ec03f00a200ac755800b1f5a011c306850f089a3ed404e9217018d0146015800b1d56014479b819b002b)))) (q (q (q (ReplayFast.packedGroup 6 0x2495e86af00be028407b82c5039a11c4030865900a103de14d82b70cc2381c38440f18012015c4c040b3996e02cc5c78c27100a2af2075c0090d1613b436440e78fd63a4a072c65f073a039431c877b0cb90396072900f048e14ca072d0011165038e02d80e19a3a1b22066cf9103f20b442d787da81971b7c36640c7878e0a0c25840c3a2520042060c58b067e3c4a05fc0df0d9a0ba433040afa2420042027c7a70071011e033837c8073013c01c80471411026632f839d1096037a023c64d138a002435388410c96011c50080990ae21b22023c64d0c9627142b78a00807328340338039101a00ac02389eb00ab205c35c40478d2a02fa01cca0d00ce00ac0608047007e27ac18386950072280c35b8d69101608743de8373105237e4502403987c600e405740478182013c03380470d121a9c30d883d1bb23f8c02a4047941a1c1410e80c1008e27aa060c789009e1a9c420884b018201ec4fe40c194021c1432782391389013e298804f007e282205fd075101a364411f86b4809f283429880bf03da013a05fc64d068e271205cc0b30e1e14944e680b713aa1a742938337139502de29283de816701c42e18705080e08c4059837713dd02ce03380710e0a087401580b31ad228aa059c00700e102be1f18d7e815b0bb403d40ab877e138a051c3f9021900668078018813b1aac149403b807643ba04dc5c302950246151812080cb0e340514039907a22da01ac039246d003604d8bb5006a2374048800d0b924e34778829b260600dc03283010f5d0036048809b176a00d40068bb303da1c3c5db4091972a024401a409b8026186c801803480271e9c00940998cbe00243668867028e1af40f94013806a004c5ca80918c96102c5d9407f860a1a12009cbb70d221ad440587e7006a237403f8f03071a159c0548bb305fe0b342de81ed043a004a03fcb7d176e1a4401a88dd0d6a20543c680911766170c1a6837300fe344c32082b9206e20a2048c06f010b1aa4425807a81030e8435e407b8d9a36940f9401390961aa42ef83cd0d9a07cc00983a1087e1af201ac035176e18f401a8f6b176d00d65778081006a2bbc1c7807b00ff1a241a68919247e118c2338661056620a201ac07f176a1a44577864d0c9e2ecc5ca834d06e6170c01a8bab248a17b43048003079a110203fcaef00fe02063268bb280ff23743a9407b8c9e2e5203cc4cd00461ec40a981af128d01b61a6923f052a08f41104069863610da021c04303f1012649281771dc610947694011802201240128c4d000630840368c4b0c42019c5b58261152e18e403d865f030e1a44359880b0f7a01a448a8fd712da2f1c336839d09be01e406f407b804a14a203cc0250006308448a83cd07a630bc4198db680db004448a87528093004431b8069004a000c503806716d604c4024883e80d3087438280108033158c00c4025804a31340088c2100ce2dac0348bc70d2a01b462586210d66202c3b08d750e0901b6033862f16d501a6012853107120042012c6a3004900465038011184231240338b6b00d2313431186b910161ef403685630d161934581856f0d920d4c298406d80060f5c9a3406998920044351806c804b01a40128c4880d3148c0348a06804b0094036c7a703da3132034cc3f184218dc3518bc700d2312c1fd806716d601b43af8d75249d01b661f8bc702be1a6c3b487c50626141c1c8856b107101a61f382671d59016e3f5806f147501467c48f7f0836371a013c44d004d013e3258a00808f019c7eb802b8056277c023870504720ab2024c3cd23ad011e32589e4807f00fc25b86390cb500fe31c923f0b8648dc2f48221205a48e421e403d8c72015201cc4d1069900de425866104f61d52015c0370d52212c015883b03e500de01c9105005700ac31e8037007300ac4f481ed0c72279201bc02b0c360bc4351875513d227741c882f8805700ac01b8f6b13d100de0f689e506e6196c22a903723ad00ae41d82fa8027212c3aa83a10491000e00980030e1e2cd2009c01319c2000c2058b348027339400981ed0c96330a009cc3900062cd44b786a900ce2e7c0098ce10c96212c661801585fe07ca009c34d052a1c1410e91210ebe1d54887823c8007000c63a40078c6e3daa001c64d19c2000c003800b85e218e432e400797de30e477b82950699000e61c86a319ca000c0338b9e8007205c15083090c9a338412b8ce30d221ad4405876106e20c82000c0151ba2004c0008fb1011e00ac755800700063eb400584f3006e3ed42458039084e10947db8fb30a2e3c0408381d9013619643cd80e91f4d00e601b8fb5001600ac75580151ba200e400980070cae031a01bc00b0a1e004a005c03d006e3ecc009800b081a0f1420980031f5a00546e88f530056109c7db85b70c1a0b0c05c403d80563aac00a8dd10072001c03f80011f6200f40018fad076200ac75580151ba200e43768791013100f601b8fb30026002c206802100063eb40008fb1018635042268457015a397201bc0011f62000c7d683b1002a374400380eb084a113c10693508017000c7d680151ba2004c0008fb1000e125c24f8fb31f6a10947de803709721bac2b6847e8007004c1dd800309e6103424f8fb506923ecc73f80151ba23d4c0008fb1000e3504005855103ca1f541b78f370c06154c29c8fb70852) (ReplayFast.packedGroup 6 0x148c04e888b111a21dc44480d52035027601780a70a46019c03480a1016626a439a910f013902ce049802f014e148c0458089016624e4499856d098a4c12059c02f0116023c4d487350e7642043c585730a7d0286045808f0112235c05088d2814f019c034801b0116023c04480eb11ae21dc05980a681d7024c017869d00d203ac078896b10a2201448740f19ace261449a84bf10b503ae034801b0116023c4458887245603563e987790a8e21e2049c02f0a4e00bc045808f01261cd4840910f01aa48ac2a084c50a4a259a06ac06700d2027446b409380ce01a400d808b0112024c44588d7034625aa049c01b011602240d0806710ee221c04988308167130c3fa40a1898a1fd2048c8c50a8e2412034c06907f20044017869d012201a448289a90e6e1b92048c069003621e2034c01b00d2024403388770a8e1dcc1fc888d005e1a7437240918122019c1fc800d01420fe4033800d0256217a048c02f011602344d48735221e0e141c88090814f019c468409193521cf43f280b1107101a600d808b10f6019c46285470eee1cec12d8844805f006c44b89a90e6a443c048891e8037006c017891f01221ddc3e8806907f2263a034c02f0036022c047922b12f214847438982805f006c4cd802f1172019c47380a7131e01a4045808f226648ac4c1803312f1029e00d855b123e006c4a0806711ce066401788b9002e022c046854711221dcc10e87870f0a25943258919134500be00d808b011a019c473891f1122087411287051345006e0598d93005e006c06a80eb011a022c7a080a70c86022c04685c91126365c79d85fb0be63cd479f82731e71029e07586551bc61a1c043858f0c86079c2e885670d92029c07981c10a2613e2075cde30d3a1a1c04580890b6618fc84281ef1d2e1ba417a8545014a166c7228e4f0a3234642da8e4a81ab1a7400d868701aa364c84283cf1d2d035601780eb1bc61a743438089011a364c2a481e924fe10ec2b386c903563942017c687005e0354842801b0116023c0468f3d05da417a075c68701ab06cc0da86c8805f4214044808f011a398c19280f124d9006e6c980d50116022400d81e903c6390a00dc2170d3a0354343808b01120f84075849d10de166c0178d8f003602d47248351210903ae34e8687064a49fc1e7868501ee166c291806701d6170c4ca893b11be25c425f886481ef0224047849f0b9239f473a8893242617cc7308e7b04e639ba078c3791cdd03561c68687267a019c05480d51f2203ae07880eb0c962572075c08b011e03ac91540f18c96255a075c0eb0c96232a075c7d30ef2151c325890a81ab019c045808f07e6245c4c488df0a8e1ddc7c887d1245625c2061c64b124d02ce74880670a4e149405980c311a102ce045808f0166232401f88df07ae23541fc88d68167035409880a1113a00fc05940d5906e193401f88648187022c046892d10a2259c454890f0a8e22443ba82250eda25c4251824711e902ce098864d0142245a048c547012101a63e9877900d102869218546813b151c48840938262428a048c06711cd01a62a3891e80af089444840538c9619340f6805315ea2c2c4d38b0080a71ac402880330a61014632585d300e2015c1eb84c70cd2188c35c880b0fce177c10e8069102a1e343b984c300a207b4037864d01220e340498d8300a630aa049c34117c502465928fe3164d015e03481ed00de19343258c9517c2188c812880b102a1e34048821d1fae015a048c77316460e345f08d83185101a60f688c103da192c62a805100a63192030c06716ed017e0af92b880af019c5c8405383da0d02028c6230659012e061800c8087002406a40339f22001434582a68037019c034400f8c9633f2002c0090d16019c0288319000a003c8fd8148801f00140298032800b014418c83170d021abc004800f1f22006c2a58023000a073a00dc01b00a21a04265800f02ea40fc320401b801e08dc0288681001e008426581750036148c7c880670282010c0258057016619044378271272e0d542584043801e00ce00481ce803701440078f9100360c6418b86810d5e00242ab854b09a6008c2c68dc1000a1af4166400f80a20c5c18c800f0d02024a007c051062e0c64004800f257a00cc267852100ce132c0118f5b0a46010c004831706324af4019868100be002495e868107963a549cb8363088a1af41aa88a080870504059800906320c5c95e80330d02143c1e5849d00124af435788670d9a1af40fc8351059a45ec350400f80a21a047fb80510d020c5c18c800f01221484265803300c20ca404e85230e9e143c02183170d020c6401983cb0202127434082a10d7a01c433080991256112407d821b0002394c308842b0516107204ec0510d020c5c18c80938e4e1902048c009099615947ad81cb0e4e0aec323406180a201841b0885680c3014418b831900661a0435784cb0a3e017e1e18640801f014418c83170d021abc265868b012600cc00781e902da3a5404e83bb00bd003e02883170632003c0cb405180a203ac3d1866500ce1abc00483b70aca155c0488333046e173c2e185d1059600ca028c0eb0cca1abc00484cb0d164af402884510666018427586c880c3132c02fc0231eb60242028c52301d6148433280670012132c0ba80f100463d6c021805122f62602028c1410166)) (q (ReplayFast.packedGroup 6 0x19495d80bb0036016c10e802d23160bf404c8d43015e02ce3fc865a815f19c433b80db02da0dd436f8d2681331a1c03280bb0bea17dc17f897b1ab9016e17f805b013209dc69c85f51a7d026636186890d8a1a2c346828f1a1a000420a85f72512353480380e0811b09e4141802c80cb1a2c028405b9a7a09dc6a8402d8d861a24345828f1a1a19646a7806d084a107c6a58d4d07d6495c7d08478803f09ac13682e70d861a2436286870d161a3468692bb00ca098c00f802d029e038402d80691a4605dc028801a80d31b0c362816f1da21dfc06d81c880cb0c0c95d809880a3000c13280d500a2018603386cd03d61b2c174833105da19843398645086602cc221835310a90146001826501aa019c02a880b10261d843f080510282087405785d51be61b2a028c0d510961b3495d81f307420bfc19c877a80774c24197937c8007099401d805101aa1b3495d80c10d9607bc30d856b005e07ac248928701ba0bb43308ef10c8a128443184310d6a202c40987cd0fc20184046859f000647ac034406184ca00ec06a86cd03d60bb436581ef250e19843228443086500ee01d80d50d9615ac36683a11096015440987e110161d8413280671262128424c859f00ca0874057403b84ca00bc06a86cd07421b2c95d884b00aa20543c688130fc2202c3e6803b00c201ec410403ba576417c24e80df086200bc2b591eb0076173426d859f09420c0c330403b8ad6166c034803b0b3d039e17f870880ff157c25b807f224503968098435046a0d2a06ac69d0d4e14ba069c7c50ed20c1c470815f069e17e428240c58ebe3642044c089078d030632e86490d9902be057800c8167118c33040a98cb200da040c75501021982053c6a9102e1292050cf91007901860178c7700c2019c5bb8225161a0bfc050892f0f4e31ec029884b0d52192c0f98c6280c3018405080530f4e31ea030c0610d4631ea030c05510161d84607912100c1028601f8c770142192c4bf8c62814300fc6d1403d814248fc1e4803f018a0f8c45e838b007a0d3491f822124da0bb48e4825081430d3401f80a1049e0394433926a81434b7c3a6803f0a5100ee25082408017002c01d409d80164652049c00b0db1024600586da811f14c40028532811b1ba432181e70ce640ca045cdd3175d022635f84b0810f47b425b92cf0f9e01fe060877a80f31934587407180ce39a2036c02f00e101a667a864d167d015e0988322807347c407d9184806b0fe4680401b9436006c51a89630b86006c51a864f080e275a00dc01b005f18e401a401b94a2006c2b78954803700e4033802b009e0c2400d8a471382060c01782f1224d00e61c88755067500be00d8a47009e27040c18067005621cc01b84bb01d9006e01c801b14a2019c015802f00ae0494894875f221e01b41f18078805f019c0158a3f005e034c7f18a4080af0fe401183e30a6228d40198972805f006c52880670fd600bc78185cc805f28d44b9801b0592294200dc2151f9d00660a681f901cd002e00d800b1016015400d8057003223a4005880b0d2a1ad430d8787005e0e941c892e7006a224c6c08916805f0bc40ad4019811a006c02b80190016202c34a86b50c363bdc178865c8033002c405801b0d72019c45d808d0116224410e8609005e23ec32588ee8017021c3b9831d0a8e002c44e864d0142029a005c069063a002c3b98019043a01fc44780a680ff002c034801b0d6207b4002897f0a61006622687730a8e0c7426e87cd0ec21f9c045808f064e0c846c881250cd619b44748019102e029c2ef83cd00f2150448840698ee6151c18e890b0c9e2274325840b014d00be00d81ed11f5002e3b980b3005e002c034808900fe0244033809c81230874048808780ce021a048c4430ee61d843f3801b063a0c8404980a703da19ac7468817025901fe3b9807e81131dcc03f87cd011202a4033809081530c7404e40898ee6006c04780890886019c0538087012607b4054836b102e39ec1418e6e810f1dcc02b808b011a22fc3eb8385165a22ea034c00b0ee601a403fc0671196151c4854069811e022c3e6922b0e6e0224781821501aa068c445400b80fe1c1403480890eae023410e800b056101fe043864d00d301a43b9807e810f1f34045808f12e2257c91585cd131100be325802f0ee6193c033889b00ff151c44e402f8ee601fc10e802e80ff1c1403380a6805f1dcc3b0807f00ce021c6c8802e810f1dcc02b808d1176407c45f407f81d6019c3e68773010e022c04688df01221a242e182430466092c45f83870d5201fa075c01b01d61dcc2a38daf00361ac401c40eb8ee602ce03380b281ab019c46b40c38c4201c2059c90f0a8e2342049c7730e6e022c04485470125029e2bc88de813b1f343b9808b011e024405385470139029e3e68773121e151c04840a18e0a22743e687610116023c10e83210c9e19b44858541247e110c488409da4562442048c08b011e024200cc90b0032243a049c1a310f10246468922b11ad015e00d8091007e24ec02b81ed0185015e03388c5012200fc49d808b011a0d1c4828057113d024600d809306e224ec029806706e224ec00d825f11260dec0484093813a202c03388c5003635a4049409d8ee6019c04840938d72205c475406980ce226a017c54711d1006e017801b011e01a40338093014e) (ReplayFast.packedGroup 6 0x144290800b04161adc404876907f2000c183800f13a62cec262908d01a60e449738b4a801f000402885210016082c6b486950d6e20543c6880b0ee620241fc8003086a013c620801f098a034c62740038f4e004c007800301423e44126800f0042004c00180a1004a2ff402a88150f1a1aa44258c85131601ea012c00f0026000c7c88079004a01b400786910c421ad432588150f1a008400980031f2219344568af9010a2c9a012c013001e000c7c8802504de19345a140258042004c00780031f2202840338bad190a2ff45a08cfb00aa4b9c405881507221d843b9878d074a3b7462240218026003c00180a1257600940138021147a33ea013c0250026003c0018f9100ce01b4311826f01163f5c5d740258026003c00183431f2201b40508621004207b412640218026003c00186950142321462283931169007e16d85850b95003e0108ccf001e102c00f4021802615bc00fcb45005e2522009c0210026006c00f80071489007e32680130042007c05c801a80430084037864d003e004c1a389ce8043007c01f8a45002701b40098025004233f40998027003e00b4066831e804f004c01280211295009601280370256007c2ce81670076011447b87f7132e1adc4408f0f1e1a087416a880b10260c2c18680270e6e1c940bc822b03ae06740c5877d0e61011600f803f190900ee00f859d02ce009401b812b00de188c02a91091016204c39b87610c9a3a9c3928fe1043a089c013817d02f201dc0d2819f013e074419586f6806f004c033801f0b3a2dec5d88167132e0bc40108bad00e2448c00f402d8026019c0168051176100b6009801f00a200b401f8cfc805b0094009805119be01f46234025803e008456b864d0c96297c4bf8abe804300fc00f40138042007c293801300ce053429280250d7e00b466c80570e4205e40be815500e60de45f983071b560f342138e9f0f020122016c067003e1494293814d0042004c012859d006e018c03a8379005a1c843e3817902be05640ae8bed1506384c9998d9f25f613043dd87c30cd60c2c39e819f03161cb439980910fb20fd41e883b90a02122c2bd403780ce007c2928527029a008400980250d7e05f4390935b005b004c3b090910f7a4ccc5f640259d261efc3c080251b0e45fc822816107f90096039929f24464eaa010c6a300ce00845d38a6f003e2d6c0af8527173a0c3c6ce92ea8043149400fc7a700ce007c5bd8aa5191200bc012881718220d5c50a401f803e33e40b3806d005e33d401286230eaa0e4445a401f803e0084623401f80ce007c5d88021805e00b200fc309003e087489087650fc200843b1839107262ffc05888ec804344843b3881500aa00bc012401f861200848908767102a007c02a80250c1225b200fc02106121d8c1c88393003e1b32010c021005e33f41128b4505fe26443258ccf0cc200dc2508bff00730e4c09e4021828200b40108050805b029c012c00b00de2ff2010c6091462055a00fc6a917fd004e0958131158d003600688468017002c1a1806f00ce2dfc1838aa90d2a0a62005c6950016007c06186b5102a1e3440987e100ce008408780131b72448a010c00100a2007c2b183430016030c4c98fd7008a1a5403786b510121da436488150f1a204c3f0880b0ee6008425b80e5021e0092010c0670cc20bfc1c7401f82824aec00f861b0182197433c8ed8803f0d0c0a0821d00ce01bc7eb88ce801b0fe421e82bf05720d6c0f3400b8016186c0068051003e00cc26a401fa42a41447f7400da576186c1a1806f0182197433c82f10c860a5477b8c4e80170d0c037800b001a06b4627400d9fae08740a086950d6a20543c68ef10d4a4bcc05692e680170d0c033806f1772002c01d800c801702f416d40018016007c016865d04fe0a1c7ee82751aa6000428b80210bf63532016c02d003e0134330402d805a007c32e800b00b601947ee8039068901962f8800b04fe0a1c13a80218016007c8bd8d3b1a9200041018d16801701a4010800b005b1a1c345805b0a1e16b4294402180da002c2b586890d0e1a2c01683eb00420194212841b07aa35642d693a905c1019603686890d160fac005868701320192016c02d011902662d68532811b1a2c3438533001616bc697402d80da002c20f82c1096e16bc698400b8d161a24005868700b602cc1f5400b80b6023419a809900da01a400f868b0d1a02bc20d8427058212d46978d291a6a00b40748d211a6e076416b849301b2349400581770afa266468d40d980da109c13e8d34816712dc29940af866a34b204cc05b066a34ca046c05b0d0e1a2c83b8d2a80d3016c343868b0a6616dc68440659aaa355c20f8d0e80b7007c330404d8d0e1a2c299852f0b5a0d12016c6870d16145c297402180421d6c688402188321084687401f9fba007c3388633004209ac4154021803e18cc34486710d16354490a882b0cb601b41368d0d084e352c23083ea803f19cc7fb801f004200b407c867305fa253432d4021850a00b200fc02d050a036401680f9003e1b0c34486c50d0e1a2c346828100b60084026816900d2038a010c2c10b0e0d14821802109ad016e33886771d7900b600f86710cee1a1c0468065257602ec00d805b043a00b48c580991a8a02bc06d816d06ea1b7c69a40af85fa02cc6ad85fb1abd026600f8687011a))) (q (q (ReplayFast.packedGroup 6 0x9200bc00f2576129a000c63d0001003e3d38001805e006c00085cd008d000600d8001005600b433c86430c82003c018827110de112c33086d101b64a1a007c007053e41cc42a86d08003000412080228003006c08184310476000c017800b2576001c03384a1206e01141c780230d4e093c0f586cb066215ac34085d1001e0b0c683813f0001003e326800f20ae005a011c0070a61006e00382ff0cc2006c011856f11620182011c0071c0e0d0421983a308b21b4200dc02f0016001c10a801b0c96009a00dc21505fe1984250802f0016192c006802900720102008c43309e9001e01b897f000e00fc0058037068e02f402485bd0022019c8a6801b07f2000c01a80330052008c02084c5001a0c1c72a818307264b9201bd14d00360fe40018007007e002c033804d006a00cc01b803b098a0104112802d000e1a940248fc501890136026855d096e013c33c86411dca10fc068858b1e260784368404fa57647b403f404da57603548f6807f000e00fc023401b800e00fc325800a80270c24964801a8017002c009404b8016012a00dc00b0035012600580ba808f002c09440438016331a020c00b17d500ee0058b2e806b002c5cd403380163322014c00b18dd009e0058cd28047002c562401780162ce2007c00b1691003661a800b80a2009c00581410ac6003400b400b8016019c006802705b1002e007800b001e003401380670326008c033800f001a239418b821300ba02ac7ba86af0041008e0288023005235f47ba4029801a00da007c63923ae01442f2800f0c7217141188efb25be1c7401d8f74801b014435880330a62009c014814100a2019c00640298d62003c4bf808e804f009c354800e804f014401a84e700a23e44028800f004e00d41f280410052010c02380490c8a1984366843f0519011e028802707ca00a42b28047003e14748914047804e014400783e507ba1c7435880468093009c02883e50052003c1ee871d0d62118425b8645008f16cc839816a805302540148908806b009c028800f0aca00d46be84cb0d5e051409f8eff0087010407940359eea009c03684b70df23d1c8bd9051018e448a013c051001e159401383f9009200da013cf7500a200cc01540258ad2007a00cc84b0eaa0ce41d080d0802f019c1c7801e8027004c354801b00ce2eec00b8ae30256324400c8d01025e314200cc0671776005c01a40138036019c00b8013008e006c0338bbb002e2b8c0958c91004a0e448ed8019009e00cc5a6402580ce2eec00b8ae30036301c96987610f0e0e9c648401798a206640128027002e0132013c025009a1584094843d096e198404b82fd1e260ce4068402580ce2eec18480250006006c68092c919ce010c2984025804e0e340124017802e10f2027c2af019e069201aca5115c600d46288805000500d62ce8034809b167401a80d5002226948f6807f0059010e0218537169a0c241278c91072206c415587628097005c01340258b9a04a2003c04d004a001c029806d011202dc9384025809a16242c58fff004a10bc035402580a61982003c527004a001c1f54025804a032402992ed009a162434e858b017d0096293805325da01342d785890b160fe434e806701be013c0528db725c20ef401281c5009649fc1e785c30041009648384e90b860092027c52700a64bb4026858b0b12037c2d485250146001c02b86bf009e0154033814d00da26b49d54057809a16a434e808680ab45ec04183a908f9013600385250d3a014c31e930312060154026866280ab157c04340538b5a364a027c635120501360268281050a4d2a026c52707d60224036404b838a02d42938446800300040ca4049800240c2022c00108c5010600080408077000414b403780020cf2016c001070100ae0008364804f000499e40258002045a010c0010d09007e00086c880272eec6038cf104aa2b8a007c00b081600f4005c0510002002c007805300de148410581ed0c9a192c11789c91602017c59240118002082a007c0010016014c037820b03da2672005c6b100a2019c0078bd716fe002c34a83070aca00440098c8100862c4496b81250f26193c635824108c2040a009c01109e63dd2008c00f17ae019c5bf830700a201b41fc85210006320450b815f0022323c37392e68023131434a862101a6446a007c00100ce0144036800f16be00442908bf72052202c3b08013041621fc6b140138a422fdc43589f715f62d7c81488090f8a20443f487a510161d841fc8003098a23e45e480210f66358c7a58223043e049c00f8c0507f642b42df85050aee024404981770e9222d44cb842d01de0bcc04e8600802301b4028800f0026008400886b88043186c31084d51809004e019886b0d6e004640a878d10261f84175400f934e003c00580511f222c12007c6950d62019c00786b710261f8440587730ec20a84028800b0026008400886a706b10046023801080430004150836480234aec00084cb1a0e00843538025062a10dc22885d1027e0c444a9817f0a3e1f5c2b585a10021009601086a70d0200943f992570c810096265835d0d4e15ac2cb85990a1e1a0468385650c8249fc01287930a3640dc0e280cb0cc10096036812509de012c0a189750961008600086a70996070a009c6b10a62003e03380510a42003c5d4802b00be2db2007c0010d2a) (ReplayFast.packedGroup 3 0x8c15c801b0d9a4aec00780150d96005c05480070022196400e864105ea00841a8835e803b001400f8023001e005495d80170152001c004801b0d96116433f863f031e007404d8017000e220a011c00f000a007c00a92bb002e02a4003800900361b2c36684591096140c07a8499225e004432c863900ce190c163813b0cfe09a4491802309e20094294402384fa016406b401580361b2c95d866101020ad424e8644800b003c425801b257600543638017000e00140118f49110500961f5806d0d7e1a82011c005001e212c00d86cb0d9a07bc95d8007040e039a002c00f000e3f8c002401b8d52003a002c0050012)) (q (ReplayFast.packedGroup 2 0x1442586a900ce1b34365905f071e07bc24e801f0a860344016400584de003c002801f0012005477c801b0d964aec0078017000a007c00a80a9000e19fc14e4007801e006c365801d000a007c01180152576005c054800700121b3422c806d093244bc00886390226373431f802106a21a8200ec005003e) (q (ReplayFast.packedGroup 1 0xc00c4005800600f40234003802e001431c856f1f22002c001864b0085000e00281990096000c2b780170c72002c033864b001a004c01a4005801e) (ReplayFast.packedGroup 0 0x2e18f400280170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30189 : (runProg 6 (evenMask 217) (s30189,get4 s30189 0) p30189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h96 h100 h108 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u119 := (R u127 (R u120 (R u117 Z2853 117) 120) 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R Z7761 u28 28),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4815 u76 76) u93 93),Z811,Z811⟩,⟨Z1788,Z5488,Z1788,Z1788⟩,⟨Z2638,Z6856,Z2638,Z2638⟩⟩,⟨⟨(R Z166 u20 20),(R Z4076 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),Z4956,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),(R Z5619 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7040,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4364,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1224 120),(R Z5224 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2210 u44 44),Z5841,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z603,Z4614,Z603,Z603⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5350 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,Z6734,Z2428,Z2428⟩,⟨Z3611,(R (R Z7467 u16 16) u119 119),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R (R Z4840 u76 76) u100 100),Z873,Z873⟩,⟨Z1828,(R (R Z5525 u93 93) u100 100),Z1828,Z1828⟩,⟨Z2674,(R Z6886 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z285,(R Z4206 u100 100),Z285,Z285⟩,⟨Z1076,(R Z4980 u96 96),Z1076,Z1076⟩,⟨Z2030,(R Z5661 u100 100),Z2030,Z2030⟩,⟨(R u121 Z3047 121),(R (R Z7081 u16 16) u119 119),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5256 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2269 108),(R Z6174 u16 16),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3433,Z7275,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4686,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u127 Z1598 127),Z5376,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6756,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3651,Z7550,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3996 u76 76) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R Z4874 u76 76),Z908,Z908⟩,⟨(R u117 Z1903 117),(R Z5553 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6912,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4260 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,Z5005,Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R Z5696 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u128 128),(R Z7129 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z476,(R Z4463 u96 96),Z476,Z476⟩,⟨Z1340,Z5286,Z1340,Z1340⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6410 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,(R Z7342 u119 119),Z3489,Z3489⟩⟩,⟨⟨Z695,(R Z4749 u76 76),Z695,Z695⟩,⟨(R u65 Z1695 65),(R Z5420 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6787 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z7612,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,(R Z4024 u76 76),Z88,Z88⟩,⟨Z958,Z4931,Z958,Z958⟩,⟨Z1951,(R (R Z5596 u96 96) u100 100),Z1951,Z1951⟩,⟨(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),Z6965,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5042,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5768,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z7164,Z3326,Z3326⟩⟩,⟨⟨Z514,Z4532,Z514,Z514⟩,⟨Z1379,(R (R Z5327 u93 93) u96 96),Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z6713,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,(R Z7432 u16 16),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R Z4791 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z5454,Z1746,Z1746⟩,⟨Z2589,Z6823,Z2589,Z2589⟩,⟨Z3762,Z7716,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,Z7800,(R u1 Z10 1)⟩,⟨(R u1 Z825 1),(R (R Z4820 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1805,Z5501,Z1805,Z1805⟩,⟨Z2649,Z6861,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4087,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z4961,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1990 7),(R Z5630 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7051,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4374 u93 93) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5235 u96 96) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2216 108),(R Z5970 u16 16),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z623,Z4627,Z623,Z623⟩,⟨(R u126 Z1544 126),(R Z5355 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2435 127),Z6740,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3616,(R Z7472 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R (R Z4844 u76 76) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,(R Z5532 u93 93),Z1837,Z1837⟩,⟨(R (R Z2691 u20 20) u56 56),Z6890,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z293,Z4215,Z293,Z293⟩,⟨Z1088,(R Z4985 u96 96),Z1088,Z1088⟩,⟨Z2048,(R Z5666 u100 100),Z2048,Z2048⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7096,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z446,(R Z4428 u96 96),Z446,Z446⟩,⟨Z1315,Z5261,Z1315,Z1315⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6306 u16 16),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3441,(R Z7294 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z680,Z4703,Z680,Z680⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5384,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u108 Z2481 108),(R Z6764 u16 16),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3663,Z7581,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4002 u76 76) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z4883 u76 76),Z932,Z932⟩,⟨(R u117 Z1914 117),(R Z5566 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),(R Z6922 u28 28),(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4267 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),Z5014,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2102 57),Z5723,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7135 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4478 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1361,Z5296,Z1361,Z1361⟩,⟨Z2336,(R Z6494 u28 28),Z2336,Z2336⟩,⟨Z3500,Z7372,Z3500,Z3500⟩⟩,⟨⟨Z701,(R Z4773 u76 76),Z701,Z701⟩,⟨(R u65 Z1704 65),(R Z5425 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6794,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3719,Z7624,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4939 u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1957,(R Z5601 u96 96),Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z6987,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4315 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5197,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2166 108),Z5781,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3341,Z7181,Z3341,Z3341⟩⟩,⟨⟨Z532,Z4558,Z532,Z532⟩,⟨Z1386,(R Z5332 u93 93),Z1386,Z1386⟩,⟨Z2396,Z6717,Z2396,Z2396⟩,⟨Z3572,(R Z7439 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R Z4797 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5459,Z1758,Z1758⟩,⟨(R Z2607 u118 118),Z6831,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3789,(R Z7742 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7817 u119 119),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4827 u76 76) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u100 100),(R (R Z5513 u93 93) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2661 u119 119),Z6869,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4102,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1021 84),(R Z4968 u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1996 7),(R Z5641 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7071 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4391 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5241 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2221 108),Z6002,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3417,(R Z7252 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z647,Z4644,Z647,Z647⟩,⟨Z1553,Z5363,Z1553,Z1553⟩,⟨Z2440,Z6745,Z2440,Z2440⟩,⟨Z3621,(R (R Z7488 u16 16) u119 119),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3975 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R Z4852 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R Z5536 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2697 120),Z6894,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4230,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1097 u30 30),(R Z4992 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2055 u56 56),(R Z5678 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,Z7101,Z3071,Z3071⟩⟩,⟨⟨Z456,(R Z4434 u96 96),Z456,Z456⟩,⟨Z1325,Z5268,Z1325,Z1325⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6330 u16 16),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3447,(R Z7301 u16 16),Z3447,Z3447⟩⟩,⟨⟨Z684,(R (R Z4737 u76 76) u93 93),Z684,Z684⟩,⟨(R u1 Z1666 1),Z5395,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z6774,Z2489,Z2489⟩,⟨Z3689,(R Z7591 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R Z4892 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u54 Z1927 54),(R Z5575 u93 93),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6934 u16 16),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4275,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5021,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7147,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z491,(R Z4492 u100 100),Z491,Z491⟩,⟨Z1368,(R Z5313 u93 93),Z1368,Z1368⟩,⟨(R Z2346 u125 125),(R Z6562 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3506,(R Z7406 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R Z4777 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,(R Z5434 u96 96),Z1714,Z1714⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3739,Z7671,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4043 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z4945,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1965,(R Z5608 u96 96),Z1965,Z1965⟩,⟨(R u121 Z2949 121),(R Z6996 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4328,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨Z2187,Z5805,Z2187,Z2187⟩,⟨Z3355,(R (R Z7192 u16 16) u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z541 u76 76),Z4567,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1391,(R Z5338 u93 93),Z1391,Z1391⟩,⟨Z2405,(R Z6721 u28 28),Z2405,Z2405⟩,⟨Z3589,(R (R Z7448 u16 16) u28 28),Z3589,Z3589⟩⟩,⟨⟨Z788,(R Z4802 u76 76),Z788,Z788⟩,⟨(R Z1762 u100 100),Z5467,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,(R Z6840 u28 28),Z2613,Z2613⟩,⟨Z3818,(R Z7748 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4833 u76 76) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R Z5519 u93 93) u96 96),Z1821,Z1821⟩,⟨(R Z2665 u119 119),Z6881,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R Z1049 u53 53),(R Z4973 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),(R Z5655 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z7076 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4403 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5249 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6078,Z2226,Z2226⟩,⟨Z3425,Z7267,Z3425,Z3425⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨Z1559,Z5368,Z1559,Z1559⟩,⟨(R u127 Z2446 127),Z6750,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3644,(R Z7526 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3986 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R Z4861 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u53 53),(R Z5544 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6899,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4247,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1107,(R Z4996 u100 100),Z1107,Z1107⟩,⟨(R u120 Z2072 120),(R Z5687 u100 100),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7118 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R Z4443 u96 96),Z462,Z462⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,⟨Z3454,(R Z7333 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z690,(R Z4743 u76 76),Z690,Z690⟩,⟨Z1680,Z5403,Z1680,Z1680⟩,⟨(R Z2504 u128 128),(R Z6782 u16 16),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3696,(R (R Z7596 u28 28) u119 119),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4018 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z4925 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u54 Z1934 54),(R (R Z5590 u96 96) u100 100),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u120 Z2923 120),(R Z6941 u16 16),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4284,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨Z497,Z4516,Z497,Z497⟩,⟨Z1373,Z5317,Z1373,Z1373⟩,⟨(R u126 Z2382 126),Z6634,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z7418 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R Z4784 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z5443 u100 100),Z1735,Z1735⟩,⟨(R u54 Z2573 54),Z6815,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3757,Z7698,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4067 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1009 84),(R Z4952 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1974 u118 118),(R Z5612 u96 96),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2955 121),Z7020,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4345,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5214,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2206,Z5821,Z2206,Z2206⟩,⟨Z3373,(R Z7199 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4583,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1429 84),(R Z5343 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2423,Z6729,Z2423,Z2423⟩,⟨Z3596,(R Z7461 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4808 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1771,Z5476,Z1771,Z1771⟩,⟨Z2629,(R Z6845 u28 28),Z2629,Z2629⟩,⟨Z3824,(R (R Z7753 u28 28) u119 119),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7777,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4816 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z5489,Z1790,Z1790⟩,⟨Z2642,Z6857,Z2642,Z2642⟩⟩,⟨⟨(R u84 Z179 84),Z4080,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1014 84),Z4958,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1984 7),(R Z5625 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7043 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z386,(R (R Z4370 u93 93) u96 96),Z386,Z386⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5228 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2212 u44 44),Z5845,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,Z7219,Z3382,Z3382⟩⟩,⟨⟨Z609,Z4615,Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5352 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),Z6735,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3613,(R Z7468 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z881,(R (R Z4841 u76 76) u100 100),Z881,Z881⟩,⟨Z1830,(R (R Z5526 u93 93) u100 100),Z1830,Z1830⟩,⟨Z2680,Z6887,Z2680,Z2680⟩⟩,⟨⟨Z287,Z4210,Z287,Z287⟩,⟨Z1077,(R Z4981 u96 96),Z1077,Z1077⟩,⟨Z2031,(R Z5663 u100 100),Z2031,Z2031⟩,⟨(R u121 Z3048 121),(R Z7085 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R (R Z4422 u96 96) u100 100),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5258,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2271 108),(R Z6194 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3434,Z7276,Z3434,Z3434⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4687,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5377,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6757,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3654,Z7558,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3998 u76 76) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z4876 u76 76),Z909,Z909⟩,⟨(R u117 Z1905 117),(R Z5559 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R Z6917 u16 16),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4262 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,Z5006,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z5710,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z7130 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z483,(R Z4464 u96 96),Z483,Z483⟩,⟨Z1341,Z5287,Z1341,Z1341⟩,⟨Z2323,Z6422,Z2323,Z2323⟩,⟨Z3491,(R Z7355 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z696,(R Z4768 u76 76),Z696,Z696⟩,⟨(R u65 Z1698 65),(R Z5421 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6788 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3715,Z7613,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4935,Z969,Z969⟩,⟨Z1952,(R Z5598 u96 96),Z1952,Z1952⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6976,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4295,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5045,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5769,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,Z7165,Z3333,Z3333⟩⟩,⟨⟨Z515,Z4535,Z515,Z515⟩,⟨Z1381,(R (R Z5328 u93 93) u100 100),Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z6714,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,(R (R Z7434 u16 16) u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R Z4792 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨Z2590,Z6824,Z2590,Z2590⟩,⟨Z3763,Z7724,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,Z7801,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z4821 u76 76) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1808,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1808,Z1808⟩,⟨Z2655,Z6864,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4091,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1018 84),Z4964,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1992 7),(R Z5633 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7061,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4379 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5236 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2217 108),Z5978,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3388,Z7241,Z3388,Z3388⟩⟩,⟨⟨Z625,Z4628,Z625,Z625⟩,⟨(R u126 Z1545 126),(R Z5356 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2437 127),Z6741,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3618,(R (R Z7473 u16 16) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R (R Z4847 u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5533 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2693 120),(R Z6891 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z294,Z4218,Z294,Z294⟩,⟨(R u54 Z1089 54),(R Z4986 u96 96),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2052,(R Z5670 u100 100),Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R Z7097 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z452,(R Z4430 u96 96),Z452,Z452⟩,⟨Z1317,Z5262,Z1317,Z1317⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6310 u16 16) u28 28),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3443,(R (R Z7297 u16 16) u28 28),Z3443,Z3443⟩⟩,⟨⟨Z681,Z4704,Z681,Z681⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5390,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2482,(R Z6769 u28 28),Z2482,Z2482⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4004 u76 76) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z4884 u76 76),Z935,Z935⟩,⟨Z1919,(R Z5567 u93 93),Z1919,Z1919⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6925,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4271,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),Z5015,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2112 121),Z5725,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R Z7136 u28 28) u119 119),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4482 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1363 u28 28),Z5298,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),(R Z6538 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3501,(R Z7402 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z703,(R Z4774 u76 76),Z703,Z703⟩,⟨Z1706,(R Z5429 u93 93),Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z6796 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,(R Z7645 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4032 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4940 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1959,(R Z5602 u96 96),Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z6993 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4319 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5198,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2173 108),Z5789,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3351,(R Z7188 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z535,Z4559,Z535,Z535⟩,⟨Z1388,(R Z5333 u93 93),Z1388,Z1388⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,⟨Z3574,(R Z7441 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4799 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),Z5462,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2608 u118 118),Z6832,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3795,(R Z7743 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7824,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z4828 u76 76) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u100 100),(R (R Z5514 u93 93) u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2662 u119 119),Z6872,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4103,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1022 84),(R Z4969 u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1997 7),(R Z5645 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R (R Z7072 u16 16) u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4395 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5245 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2222 108),Z6010,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3418,(R (R Z7256 u28 28) u119 119),Z3418,Z3418⟩⟩,⟨⟨(R Z649 u93 93),Z4650,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1554,Z5365,Z1554,Z1554⟩,⟨(R u127 Z2441 127),Z6746,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R Z4853 u76 76),Z897,Z897⟩,⟨Z1873,(R Z5537 u93 93),Z1873,Z1873⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6895,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4232,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z4993 u100 100),Z1103,Z1103⟩,⟨(R u120 Z2059 120),(R Z5680 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7102,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z457,(R Z4435 u96 96),Z457,Z457⟩,⟨Z1326,Z5269,Z1326,Z1326⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6338 u16 16),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3449,(R Z7302 u16 16),Z3449,Z3449⟩⟩,⟨⟨Z686,(R (R Z4738 u76 76) u96 96),Z686,Z686⟩,⟨(R u1 Z1672 1),Z5397,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2491 108),Z6776,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3690,(R Z7592 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R Z4896 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,(R Z5579 u93 93),Z1928,Z1928⟩,⟨(R (R (R Z2849 u53 53) u56 56) u63 63),(R (R Z6936 u16 16) u28 28),(R (R (R Z2849 u53 53) u56 56) u63 63),(R (R (R Z2849 u53 53) u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4279,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5023,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z5736,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7150,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4494 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1369,(R Z5314 u96 96),Z1369,Z1369⟩,⟨(R Z2347 u125 125),(R (R Z6566 u28 28) u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,(R (R Z7413 u16 16) u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R Z4778 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5435 u96 96),Z1723,Z1723⟩,⟨Z2560,Z6810,Z2560,Z2560⟩,⟨Z3741,(R Z7689 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,(R Z4044 u76 76),Z141,Z141⟩,⟨(R u84 Z1005 84),Z4946,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1968,(R Z5609 u96 96),Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6999 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4330,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,(R Z5210 u100 100),Z1196,Z1196⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z3357,(R Z7194 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z544 u76 76),Z4570,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1392,(R (R Z5340 u96 96) u100 100),Z1392,Z1392⟩,⟨Z2408,Z6723,Z2408,Z2408⟩,⟨Z3591,(R (R Z7450 u16 16) u28 28),Z3591,Z3591⟩⟩,⟨⟨Z799,(R Z4803 u76 76),Z799,Z799⟩,⟨(R Z1764 u100 100),Z5473,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2619,(R Z6841 u28 28),Z2619,Z2619⟩,⟨Z3821,(R Z7749 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R Z4836 u76 76) u96 96),Z859,Z859⟩,⟨Z1822,(R (R Z5521 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2666,(R Z6883 u119 119),Z2666,Z2666⟩⟩,⟨⟨Z268,Z4191,Z268,Z268⟩,⟨(R u117 Z1053 117),(R Z4974 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),(R Z5656 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z7077 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4413 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u93 93),(R Z5250 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2232,(R Z6110 u16 16),Z2232,Z2232⟩,⟨Z3427,Z7270,Z3427,Z3427⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨Z1564,Z5371,Z1564,Z1564⟩,⟨Z2449,Z6751,Z2449,Z2449⟩,⟨Z3645,Z7532,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3988 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z4862 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1895 u53 53),(R Z5545 u93 93),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u84 Z2707 84),(R Z6900 u119 119),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4255,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R Z4997 u100 100),Z1108,Z1108⟩,⟨(R u120 Z2076 120),(R Z5688 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u108 Z3105 108),Z7120,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z464,(R Z4447 u96 96),Z464,Z464⟩,⟨Z1337,Z5279,Z1337,Z1337⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6362 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z7336,Z3456,Z3456⟩⟩,⟨⟨Z691,(R Z4744 u76 76),Z691,Z691⟩,⟨(R u65 Z1689 65),Z5406,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R (R Z6783 u16 16) u28 28),Z2507,Z2507⟩,⟨Z3707,Z7598,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4019 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z4926,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1936 54),(R (R Z5591 u96 96) u100 100),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R Z6943 u16 16),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4286,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5755,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7155,Z3321,Z3321⟩⟩,⟨⟨Z499,Z4518,Z499,Z499⟩,⟨Z1375,Z5319,Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z6646,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,(R Z7420 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4785 u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,(R Z5446 u100 100),Z1738,Z1738⟩,⟨Z2576,Z6816,Z2576,Z2576⟩,⟨Z3758,Z7707,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z163,(R Z4071 u96 96),Z163,Z163⟩,⟨(R u84 Z1010 84),(R Z4953 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u118 118),(R Z5615 u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2956 121),Z7025,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4347,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1212 120),Z5216,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,Z5823,Z2207,Z2207⟩,⟨Z3375,(R Z7200 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4590,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R Z5344 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2425 u63 63),Z6731,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3608,(R Z7463 u16 16),Z3608,Z3608⟩⟩,⟨⟨(R Z808 u96 96),(R Z4811 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1773,Z5481,Z1773,Z1773⟩,⟨Z2632,(R Z6846 u28 28),Z2632,Z2632⟩,⟨Z3825,(R Z7754 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,Z7780,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4818 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5494,Z1791,Z1791⟩,⟨Z2643,Z6858,Z2643,Z2643⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4082,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1015 84),Z4959,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1986 7),(R Z5626 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7046,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4371 u93 93) u96 96),Z387,Z387⟩,⟨Z1235,(R Z5229 u93 93),Z1235,Z1235⟩,⟨(R Z2213 u44 44),Z5855,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3384,Z7220,Z3384,Z3384⟩⟩,⟨⟨Z620,Z4623,Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5353 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2433 127),Z6737,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3614,(R Z7469 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z4842 u76 76) u100 100),Z882,Z882⟩,⟨Z1831,(R (R Z5527 u93 93) u100 100),Z1831,Z1831⟩,⟨(R (R Z2688 u20 20) u56 56),Z6888,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z288,Z4212,Z288,Z288⟩,⟨Z1079,(R Z4983 u96 96),Z1079,Z1079⟩,⟨Z2035,(R Z5664 u100 100),Z2035,Z2035⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7088,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z440,(R (R Z4424 u96 96) u100 100),Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5259,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2274 108),(R Z6294 u16 16),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3437,Z7285,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4688,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5380,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6759,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3656,(R Z7568 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3999 u76 76) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R Z4877 u76 76),Z915,Z915⟩,⟨(R u117 Z1909 117),(R Z5560 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z6919,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4263 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u118 118),Z5010,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),Z5711,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7131 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z484,(R Z4470 u100 100),Z484,Z484⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨Z2332,Z6442,Z2332,Z2332⟩,⟨Z3495,(R Z7356 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z699,(R (R Z4770 u76 76) u93 93),Z699,Z699⟩,⟨(R u65 Z1700 65),(R Z5423 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6790 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),Z4937,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1954,(R Z5599 u96 96),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6977,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4306,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5772,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z7170,Z3337,Z3337⟩⟩,⟨⟨Z517,Z4547,Z517,Z517⟩,⟨Z1384,(R Z5329 u93 93),Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6715,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3569,(R Z7436 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R Z4793 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨Z2596,Z6827,Z2596,Z2596⟩,⟨Z3764,(R Z7734 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7809,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4824 u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u100 100),(R (R Z5510 u93 93) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2659,Z6866,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z4966 u93 93) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1993 7),(R Z5636 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7068 u16 16),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4382 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1245 57),(R Z5237 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2219 108),(R Z5990 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3390,Z7243,Z3390,Z3390⟩⟩,⟨⟨Z632,Z4631,Z632,Z632⟩,⟨(R u126 Z1546 126),(R Z5357 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2438,Z6742,Z2438,Z2438⟩,⟨Z3619,(R Z7474 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3973 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),(R Z4849 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1843 u44 44),(R Z5534 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2694,Z6892,Z2694,Z2694⟩⟩,⟨⟨Z295,Z4224,Z295,Z295⟩,⟨(R u54 Z1092 54),(R Z4989 u96 96),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2053 u56 56),(R Z5672 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3059 121),Z7099,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z453,(R Z4431 u96 96),Z453,Z453⟩,⟨Z1320,Z5263,Z1320,Z1320⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6318 u16 16),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3445,(R Z7299 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z682,(R Z4734 u76 76),Z682,Z682⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5391,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),Z6771,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3668,(R Z7589 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z4887 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,(R Z5570 u93 93),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6926,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4272,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u118 118),Z5016,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2115 121),Z5726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7145,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4486 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1364 u28 28),Z5301,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),(R Z6542 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3503,(R Z7403 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z704,(R Z4775 u76 76),Z704,Z704⟩,⟨Z1712,(R Z5432 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6803,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,(R Z7647 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4041 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z4941,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1961,(R Z5603 u96 96),Z1961,Z1961⟩,⟨(R u57 Z2947 57),(R Z6994 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4322 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5200,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2175 108),Z5790,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3352,(R Z7189 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z538,Z4562,Z538,Z538⟩,⟨Z1389,(R Z5334 u93 93),Z1389,Z1389⟩,⟨Z2402,Z6719,Z2402,Z2402⟩,⟨Z3575,(R (R Z7445 u16 16) u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4800 u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),Z5465,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2611 u118 118),Z6834,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3799,(R Z7746 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7825,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4830 u76 76) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z5515 u93 93) u96 96),Z1817,Z1817⟩,⟨Z2663,Z6875,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4104,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4971 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z5653 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z7074 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4396 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5247 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),Z6030,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3422,Z7258,Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),Z4651,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1555,Z5366,Z1555,Z1555⟩,⟨(R u127 Z2443 127),(R Z6747 u119 119),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3635,Z7494,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,(R Z3982 u76 76),Z35,Z35⟩,⟨(R u84 Z901 84),(R Z4857 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1882,(R Z5540 u93 93),Z1882,Z1882⟩,⟨(R u84 Z2701 84),Z6896,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z305 7),Z4235,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1104,(R Z4994 u100 100),Z1104,Z1104⟩,⟨(R u120 Z2064 120),(R Z5681 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7106 u119 119),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R Z4439 u96 96),Z459,Z459⟩,⟨Z1328,Z5270,Z1328,Z1328⟩,⟨Z2295,(R Z6342 u16 16),Z2295,Z2295⟩,⟨Z3451,Z7320,Z3451,Z3451⟩⟩,⟨⟨Z687,(R (R Z4739 u76 76) u100 100),Z687,Z687⟩,⟨(R u1 Z1674 1),Z5398,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2493 108),(R Z6779 u16 16),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3691,(R Z7594 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4014 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z4921,Z943,Z943⟩,⟨(R u54 Z1930 54),(R (R Z5587 u96 96) u100 100),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6938 u16 16),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4282,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5029,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z5741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z7151 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4506 u100 100),Z493,Z493⟩,⟨Z1370,(R Z5315 u100 100),Z1370,Z1370⟩,⟨(R u126 Z2377 126),Z6602,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z7415 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4779 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5436 u96 96),Z1724,Z1724⟩,⟨(R u54 Z2566 54),Z6811,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3754,(R Z7690 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z156,Z4058,Z156,Z156⟩,⟨(R u84 Z1006 84),Z4947,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1971 u118 118),(R Z5610 u96 96),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2952 121),Z7016,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4331,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),Z5211,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2200,Z5817,Z2200,Z2200⟩,⟨Z3359,(R Z7195 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z545,Z4571,Z545,Z545⟩,⟨Z1393,(R Z5341 u96 96),Z1393,Z1393⟩,⟨Z2412,Z6724,Z2412,Z2412⟩,⟨Z3593,(R (R Z7451 u16 16) u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4806 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1767,Z5474,Z1767,Z1767⟩,⟨Z2620,(R Z6842 u28 28),Z2620,Z2620⟩,⟨Z3822,(R Z7751 u28 28),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4838 u76 76) u100 100),Z864,Z864⟩,⟨Z1824,(R (R Z5522 u93 93) u100 100),Z1824,Z1824⟩,⟨Z2668,Z6884,Z2668,Z2668⟩⟩,⟨⟨Z269,(R Z4199 u93 93),Z269,Z269⟩,⟨(R u117 Z1062 117),(R Z4977 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),(R Z5657 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7079 u16 16),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4414 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5251 u100 100),Z1288,Z1288⟩,⟨Z2233,(R Z6130 u28 28),Z2233,Z2233⟩,⟨Z3428,(R Z7271 u119 119),Z3428,Z3428⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4674,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1579 u63 63),Z5374,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,Z6753,Z2454,Z2454⟩,⟨Z3647,Z7541,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3990 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R Z4863 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1897 u53 53),(R Z5549 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6902 u16 16),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4258 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,(R Z5000 u100 100),Z1110,Z1110⟩,⟨(R Z2078 u100 100),(R Z5691 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u108 Z3107 108),Z7121,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z472,(R Z4461 u96 96),Z472,Z472⟩,⟨Z1338,Z5283,Z1338,Z1338⟩,⟨(R (R Z2318 u46 46) u61 61),Z6394,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,Z7337,Z3458,Z3458⟩⟩,⟨⟨Z692,(R Z4745 u76 76),Z692,Z692⟩,⟨(R u65 Z1692 65),Z5410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6785 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z7607,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4022 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),Z4927,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R (R Z5592 u96 96) u100 100),Z1937,Z1937⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R Z6961 u28 28),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4288,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5037,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨Z3322,Z7156,Z3322,Z3322⟩⟩,⟨⟨Z500,Z4523,Z500,Z500⟩,⟨Z1376,Z5320,Z1376,Z1376⟩,⟨(R u126 Z2386 126),(R Z6650 u119 119),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R Z7421 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4786 u76 76) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R Z5448 u100 100),Z1743,Z1743⟩,⟨(R u54 Z2579 54),(R Z6819 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3759,Z7713,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4072 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1011 84),(R Z4954 u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1976 u118 118),(R Z5617 u96 96),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2957 121),(R Z7026 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5220,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2208,Z5826,Z2208,Z2208⟩,⟨Z3376,Z7208,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4598,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5345 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2426 u63 63),Z6732,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3609,(R Z7465 u16 16),Z3609,Z3609⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4813 u76 76) u93 93) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1779,Z5482,Z1779,Z1779⟩,⟨Z2633,(R (R Z6847 u28 28) u119 119),Z2633,Z2633⟩,⟨Z3830,(R Z7757 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,Z7798,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4819 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,Z5497,Z1803,Z1803⟩,⟨Z2647,Z6860,Z2647,Z2647⟩⟩,⟨⟨Z194,Z4083,Z194,Z194⟩,⟨(R u84 Z1016 84),Z4960,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1987 7),(R Z5627 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7048,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4372 u93 93) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5233 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2214 u44 44),Z5958,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3385,Z7222,Z3385,Z3385⟩⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5354 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2434,(R Z6738 u28 28),Z2434,Z2434⟩,⟨Z3615,(R Z7471 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R (R Z4843 u76 76) u100 100),Z884,Z884⟩,⟨Z1834,(R (R Z5530 u93 93) u100 100),Z1834,Z1834⟩,⟨(R (R Z2689 u20 20) u56 56),Z6889,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z291,Z4214,Z291,Z291⟩,⟨Z1082,(R Z4984 u96 96),Z1082,Z1082⟩,⟨Z2041,(R Z5665 u100 100),Z2041,Z2041⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7090,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z443,(R Z4427 u96 96),Z443,Z443⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5260,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2280 108),(R Z6298 u16 16),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3439,(R Z7293 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5382,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6762,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3661,(R Z7578 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4000 u76 76) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z4881 u76 76),Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z5564 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6920,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4266 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),Z5013,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2100 57),Z5715,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),(R Z7132 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z486,(R Z4474 u100 100),Z486,Z486⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨Z2334,(R Z6446 u119 119),Z2334,Z2334⟩,⟨Z3498,(R Z7357 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z700,(R (R Z4772 u76 76) u100 100),Z700,Z700⟩,⟨(R u65 Z1703 65),(R Z5424 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6791 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,Z7616,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R Z4938 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1955,(R Z5600 u96 96),Z1955,Z1955⟩,⟨(R u57 Z2941 57),(R Z6982 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4307,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5196 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2164 108),Z5777,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3339,(R Z7173 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z519,Z4555,Z519,Z519⟩,⟨Z1385,(R Z5330 u93 93),Z1385,Z1385⟩,⟨(R u126 Z2394 126),(R Z6716 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,(R Z7437 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R Z4794 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5458,Z1757,Z1757⟩,⟨Z2602,(R Z6829 u28 28),Z2602,Z2602⟩,⟨Z3776,(R Z7741 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,Z7810,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4826 u76 76) u96 96) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),(R (R Z5511 u93 93) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2660 u119 119),Z6867,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1020 84),(R (R Z4967 u93 93) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1995 7),(R Z5638 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z7069 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),(R Z4383 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z5239 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2220 108),Z5998,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3413,(R Z7250 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z646 u93 93),Z4643,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5361 u100 100),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u127 Z2439 127),Z6743,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3620,(R Z7481 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3974 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R Z4850 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1844 u44 44),(R Z5535 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2696 84),Z6893,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z296,Z4226,Z296,Z296⟩,⟨(R u54 Z1095 54),(R Z4991 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2054 u56 56),(R Z5674 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3060 121),Z7100,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z454,(R Z4432 u96 96),Z454,Z454⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6322 u16 16),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3446,(R Z7300 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z683,(R Z4736 u76 76),Z683,Z683⟩,⟨(R u1 Z1663 1),Z5392,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2487 108),Z6772,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3670,(R Z7590 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4010 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z4889 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,(R Z5572 u93 93),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6931 u119 119),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4274,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5019,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5730,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7146,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4490 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1365 u28 28),Z5305,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),(R Z6550 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3505,(R Z7404 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z4776 u76 76),Z705,Z705⟩,⟨Z1713,(R Z5433 u96 96),Z1713,Z1713⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6807,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3737,Z7668,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1003 84),Z4944,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1963,(R Z5606 u96 96),Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6995 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4327,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5201,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2177 108),Z5791,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3353,(R Z7191 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),Z4564,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,(R Z5335 u93 93),Z1390,Z1390⟩,⟨Z2403,Z6720,Z2403,Z2403⟩,⟨Z3579,(R (R Z7446 u16 16) u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4801 u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),Z5466,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2612 u118 118),Z6836,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3800,(R (R Z7747 u28 28) u119 119),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7830,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4832 u76 76) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5516 u93 93) u96 96),Z1819,Z1819⟩,⟨(R Z2664 u119 119),Z6876,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4972 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2010 71),(R Z5654 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R Z7075 u16 16),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4399 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5248 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2224 108),(R Z6062 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3424,Z7265,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),Z4654,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1556,Z5367,Z1556,Z1556⟩,⟨(R u127 Z2444 127),(R Z6749 u16 16),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3642,(R Z7524 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3983 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z4860 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R Z5543 u93 93),Z1893,Z1893⟩,⟨(R u120 Z2703 120),Z6898,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4246,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R Z4995 u100 100),Z1105,Z1105⟩,⟨(R u120 Z2070 120),(R Z5685 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7110,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z460,(R Z4442 u96 96),Z460,Z460⟩,⟨Z1331,Z5271,Z1331,Z1331⟩,⟨Z2308,(R (R Z6346 u16 16) u119 119),Z2308,Z2308⟩,⟨Z3452,(R Z7322 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z689,(R Z4741 u76 76),Z689,Z689⟩,⟨(R u1 Z1675 1),Z5401,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2498 108),(R Z6780 u16 16),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3694,(R Z7595 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4017 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),Z4922,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R (R Z5588 u96 96) u100 100),Z1931,Z1931⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z6939 u16 16),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z5745,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7152,Z3318,Z3318⟩⟩,⟨⟨Z496,Z4515,Z496,Z496⟩,⟨Z1372,Z5316,Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z6610,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3528,(R Z7416 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R Z4782 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5437 u96 96),Z1726,Z1726⟩,⟨(R u54 Z2567 54),Z6813,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3756,(R Z7692 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,⟨(R u84 Z1007 84),Z4950,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1973 u118 118),(R Z5611 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2953 121),Z7017,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4342,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5212,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2204,Z5818,Z2204,Z2204⟩,⟨Z3372,(R Z7197 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z548,Z4582,Z548,Z548⟩,⟨(R u84 Z1422 84),(R Z5342 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2414,Z6726,Z2414,Z2414⟩,⟨Z3595,(R Z7459 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R Z806 u76 76),(R Z4807 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1768,Z5475,Z1768,Z1768⟩,⟨Z2623,(R Z6843 u28 28),Z2623,Z2623⟩,⟨Z3823,(R Z7752 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3895 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,(R (R Z4839 u76 76) u100 100),Z869,Z869⟩,⟨Z1825,(R (R Z5524 u93 93) u100 100),Z1825,Z1825⟩,⟨Z2669,Z6885,Z2669,Z2669⟩⟩,⟨⟨Z270,(R Z4203 u96 96),Z270,Z270⟩,⟨(R Z1070 u93 93),(R (R Z4979 u96 96) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),(R Z5658 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z7080 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4415 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5252 u100 100),Z1296,Z1296⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4675,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u127 Z1597 127),Z5375,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3649,Z7547,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3994 u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R Z4866 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1900 117),(R Z5552 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),Z6910,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4259 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1113,Z5004,Z1113,Z1113⟩,⟨Z2083,(R Z5693 u100 100),Z2083,Z2083⟩,⟨(R u108 Z3117 108),Z7123,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z473,(R Z4462 u96 96),Z473,Z473⟩,⟨Z1339,Z5285,Z1339,Z1339⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6398 u119 119),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z7341,Z3488,Z3488⟩⟩,⟨⟨Z693,(R Z4746 u76 76),Z693,Z693⟩,⟨(R u65 Z1694 65),(R (R Z5418 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R Z6786 u16 16),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,Z7610,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,(R Z4023 u76 76),Z87,Z87⟩,⟨(R u84 Z952 84),Z4929,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1940 54),(R (R Z5593 u96 96) u100 100),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),Z6964,(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4291,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5766,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3323,Z7158,Z3323,Z3323⟩⟩,⟨⟨Z503,Z4531,Z503,Z503⟩,⟨Z1378,Z5321,Z1378,Z1378⟩,⟨(R u126 Z2388 126),(R Z6710 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,(R Z7427 u16 16),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R Z4788 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R Z5452 u100 100),Z1744,Z1744⟩,⟨(R Z2584 u58 58),Z6822,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3760,Z7715,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4074 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1012 84),Z4955,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1977,(R Z5618 u96 96),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7038 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4351,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5223 u93 93) u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2209,Z5830,Z2209,Z2209⟩,⟨Z3378,Z7210,Z3378,Z3378⟩⟩,⟨⟨Z599,Z4602,Z599,Z599⟩,⟨Z1461,(R Z5346 u96 96),Z1461,Z1461⟩,⟨(R Z2427 u63 63),(R Z6733 u16 16),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3610,(R Z7466 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4814 u76 76) u93 93) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1787,Z5486,Z1787,Z1787⟩,⟨Z2634,Z6849,Z2634,Z2634⟩,⟨Z3833,(R (R Z7758 u28 28) u119 119),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30189 ok30189)
