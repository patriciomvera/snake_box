import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695634010119) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 8633941017687197483062) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 1080987064327864416) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192090831) (lf 936849886690279432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 106507) (lf 13422911560) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 15033172026) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 134699570364428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 909828290939273254) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 8265042148516679974936) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1080969472141819968) (lf 3959873587) (lf 3959873587)) (node (lf 794715) (lf 134700510019610) (lf 794715) (lf 794715)) (lf 3178773)) (node (node (lf 10404369013426501148682) (lf 8634112148975479734316) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523358255) (lf 131955757547606) (lf 8523358255) (lf 8523358255)) (node (lf 1099008066820260036) (lf 134701583761450) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342661))) (node (node (node (lf 1597573) (lf 12080021515) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1117021358905032810) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774698310208405636) (lf 15301640199) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 1035953265466703930) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906933904) (lf 1103478675661520916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105595) (lf 936856486981271620) (lf 2105595) (lf 2105595))) (node (node (lf 12147925125) (lf 8486529178191163850776) (lf 12147925125) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 8043744296414825070664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105785658228184424395685918) (lf 137999447425056) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178785)) (node (node (lf 2214846491) (lf 8633941016587685855284) (lf 2214846491) (lf 2214846491)) (node (lf 1153027619828400288) (lf 128658162139236) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500755045) (lf 1130534360165761072) (lf 66527500755045) (lf 66527500755045)) (lf 3162463))) (node (node (node (lf 2483200005) (lf 100064887291958) (lf 2483200005) (lf 2483200005)) (node (lf 12416589991) (lf 8634112154473037873206) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921869) (lf 1103478674856214536) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 1071957875780075532) (lf 974899) (lf 974899))) (node (node (lf 113261375783050) (lf 123154631475296) (lf 113261375783050) (lf 113261375783050)) (node (lf 1450033) (lf 8412616123096857378880) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1130488178931875862) (lf 14430134423) (lf 14430134423)) (node (lf 17248952513) (lf 130849266532440) (lf 17248952513) (lf 17248952513))) (node (node (lf 117659959222418) (lf 819749698637578284) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107986125593821334) (lf 1053952272424058952) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288977) (lf 1130525563267301412) (lf 6510288977) (lf 6510288977)) (lf 3260715)) (node (node (lf 87046201075363972919787536) (lf 8265123228703135580212) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505150531) (lf 8855419057754612645974) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545428901930) (lf 1103512763743715396) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3342697))) (node (node (node (lf 319495) (lf 8456192011) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 1053947873035026490) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1130484879725854732) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 8633895965198249279512) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 8412697187890150195264) (lf 132504104607919) (lf 132504104607919)) (node (lf 12691792317210438467608) (lf 137998776336406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227913)) (node (node (lf 88520954929289) (lf 900814491930394668) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 119855223881804) (lf 16711622809) (lf 16711622809)) (node (lf 7181459523) (lf 137999850078246) (lf 7181459523) (lf 7181459523)) (lf 3522869)) (node (node (lf 3422871587) (lf 963870381587251254) (lf 3422871587) (lf 3422871587)) (node (lf 15503794371) (lf 8855446081551400173658) (lf 15503794371) (lf 15503794371)) (node (lf 15906676909) (lf 16442523736) (lf 15906676909) (lf 15906676909)) (lf 3391859)))) (node (node (node (node (lf 548869) (lf 981868290979348504) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 900819989488533558) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1053967665586847844) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411994831) (lf 7674728314962298044424) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155211) (lf 117653516156939) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 16107044922) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 1130534357749841932) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2039929) (lf 101166210678822) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 117657945423896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1080973869248512072) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1103473178908606496) (lf 53332690034775) (lf 53332690034775)) (lf 3162391)) (node (node (lf 10805797013) (lf 9150638997438796218412) (lf 10805797013) (lf 10805797013)) (node (lf 11732417493144888000542) (lf 125358956118106) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1099008066820014244) (lf 138001058758704) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391821))) (node (node (node (lf 1335443) (lf 100059450884103) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8486484158687564480566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1103463281693196296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792259289136) (lf 7674512144379207122956) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 253963) (lf 15704612970) (lf 253963) (lf 253963)) (node (lf 385067) (lf 1053968763756265530) (lf 385067) (lf 385067)) (node (lf 5839151171) (lf 1103489670777962516) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 114361558040656) (lf 2105581) (lf 2105581))) (node (node (lf 84022336846697872777953286) (lf 1053925884144992280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691307031) (lf 981894678385999944) (lf 3691307031) (lf 3691307031)) (node (lf 123710025162959) (lf 1130534359092019232) (lf 123710025162959) (lf 123710025162959)) (lf 3326241)) (node (node (lf 2080595991) (lf 12080218164) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 128658296356966) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755017) (lf 138002669437008) (lf 66527500755017) (lf 66527500755017)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 475143) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 9150639002936354357302) (lf 11879620745) (lf 11879620745)) (node (lf 5436448837) (lf 1103489669972656136) (lf 5436448837) (lf 5436448837)) (node (lf 2056437) (lf 675621313871790100) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 128652189614186) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 117660629778496) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 1103473178237517846) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3187075)) (node (node (lf 48929945346069) (lf 11543199788) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 14362001484) (lf 12953526455) (lf 12953526455)) (node (lf 123710025113761) (lf 1130534359360454692) (lf 123710025113761) (lf 123710025113761)) (lf 3440941)) (node (node (lf 12953329809) (lf 9150611980239078457396) (lf 12953329809) (lf 12953329809)) (node (lf 11953940559313576148996) (lf 8855446079352376918102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407411962027) (lf 138002265997386) (lf 131407411962027) (lf 131407411962027)) (lf 3457387))) (node (node (node (lf 9740205138888510980100) (lf 12885426183) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 13422362682) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 1103472078054785036) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 101165807894560) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 10201022488) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1008911878103760960) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087627) (lf 1130534358420930582) (lf 6376087627) (lf 6376087627)) (lf 3178765)) (node (node (lf 101715631349909) (lf 117659287601196) (lf 101715631349909) (lf 101715631349909)) (node (lf 1414162721943142426) (lf 1080989262411497548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 1103512761730449446) (lf 15369789603) (lf 15369789603)) (lf 3211583)) (node (node (lf 12013838499) (lf 1035927976698921014) (lf 12013838499) (lf 12013838499)) (node (lf 15503843523) (lf 1026940570264436826) (lf 15503843523) (lf 15503843523)) (node (lf 69826572574827) (lf 138003608305758) (lf 69826572574827) (lf 69826572574827)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 94561892663303) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 100064014467126) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 8855491124144743727206) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 936823496263729160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 9329164364) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1008926169741606970) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353737) (lf 1103469879568367636) (lf 132506252353737) (lf 132506252353737)) (node (lf 206716307046488) (lf 101166479114282) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10182836929063844724740) (lf 126454038577176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856932) (lf 119860189937736) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701855) (lf 1130500274231050272) (lf 69825498701855) (lf 69825498701855)) (lf 3293463)) (node (node (lf 12684845205) (lf 100067638165556) (lf 12684845205) (lf 12684845205)) (node (lf 175926222913568) (lf 14630764634) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 1103496269726875696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260753))) (node (node (node (lf 1089541) (lf 12214255627) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 8412724203990356328502) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 1130488177992351752) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419117745) (lf 8781316788803793485836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 647215) (lf 16644137080) (lf 647215) (lf 647215)) (node (lf 909359) (lf 1117021358502264890) (lf 909359) (lf 909359)) (node (lf 14430134419) (lf 1130517865612050452) (lf 14430134419) (lf 14430134419)) (node (lf 1941693) (lf 936856480538820676) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 8855464086054305038408) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 1103478676735262756) (lf 123160269373646) (lf 123160269373646)) (lf 3211559)) (node (node (lf 6375596055) (lf 119858847760436) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 131957099724906) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642313) (lf 16443179112) (lf 66528037642313) (lf 66528037642313)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 119856096297018) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275492) (lf 1116992771602710582) (lf 101166882275492) (lf 101166882275492)) (node (lf 12248998395249496195084) (lf 1130517864806744072) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056439) (lf 7674755343157132083220) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 94568200896536) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 126456722931776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 1103478675795738646) (lf 66526426882121) (lf 66526426882121)) (lf 3293443)) (node (node (lf 18143619751945) (lf 7379562415175108132908) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 15435874380) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564843680) (lf 1130500274633703462) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244337)) (node (node (lf 123705863905425) (lf 1035926878798266420) (lf 123705863905425) (lf 123705863905425)) (node (lf 125357748953282) (lf 9150611998930776129622) (lf 125357748953282) (lf 125357748953282)) (node (lf 9224444023324234301610) (lf 1130534361910591562) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309935))) (node (node (node (lf 10268778629) (lf 981890277923356679) (lf 10268778629) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 1117002666804314170) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1958095) (lf 1130496974353940492) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 792723701350400036) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 1080947480969297944) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 1026926276613275712) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (lf 3293453)) (node (node (lf 828750302635278484) (lf 128654404042796) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685058221) (lf 1117019159478976588) (lf 12685058221) (lf 12685058221)) (node (lf 15772442819) (lf 134702523826218) (lf 15772442819) (lf 15772442819)) (lf 3350935)) (node (node (lf 15235080355) (lf 100064014319670) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258818) (lf 1053962168028708954) (lf 126457663258818) (lf 126457663258818)) (node (lf 69826438324327) (lf 5460866824533992112136) (lf 69826438324327) (lf 69826438324327)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936880133685292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 125356540198966) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1080990362862747750) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270329483274) (lf 14630871130) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707709974640019669132) (lf 119855223881786) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898670280) (lf 1103473178103300116) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 136905708437688) (lf 1071957878195994672) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12147925139) (lf 10201579544) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 128656283091016) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451359) (lf 1130511269347491872) (lf 69825364451359) (lf 69825364451359)) (lf 3195163)) (node (node (lf 103364831690900) (lf 1053941275965210676) (lf 103364831690900) (lf 103364831690900)) (node (lf 869298094524989600) (lf 131956428636256) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911015) (lf 1130525564072607792) (lf 16040911015) (lf 16040911015)) (lf 3342675))) (node (node (node (lf 4630585349) (lf 1053942375476805643) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 8634103147273783115830) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053962173196812426) (lf 1130493675550572552) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9445818464107209818288) (lf 765688909446594572) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1695889) (lf 1008926172627337306) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 134700107366420) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018097) (lf 1071964470836396100) (lf 17249018097) (lf 17249018097))) (node (node (lf 100065759912082) (lf 8043600165833586163756) (lf 100065759912082) (lf 100065759912082)) (node (lf 1107986675685277862) (lf 8855473093253559795784) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510338137) (lf 1103489671851704356) (lf 6510338137) (lf 6510338137)) (lf 3326247)) (node (node (lf 53330676293657) (lf 128654940913716) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 16107159664) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 1130514570298343492) (lf 1925227) (lf 1925227)) (lf 3408231))) (node (node (node (lf 13221798021) (lf 128649974464523) (lf 13221798021) (lf 13221798021)) (node (lf 101166882259080) (lf 981890277923356730) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 134699302060040) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 101165136805910) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 12885934144) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 1103489670912180246) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 10330573015638421454856) (lf 864785694911365164) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416622745) (lf 1032268) (lf 12416622745) (lf 12416622745)) (node (lf 6778806339) (lf 1130514568285077542) (lf 6778806339) (lf 6778806339)) (lf 3375413)) (node (node (lf 1335331) (lf 864791188308705334) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 1080981566769725526) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726117) (lf 138002668781648) (lf 15906726117) (lf 15906726117)) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 1053947873035026443) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 123151745384506) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 138001058463756) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 8855301930079440338968) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8855491103254022799424) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868874) (lf 1130514567479771162) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244303)) (node (node (lf 1269787) (lf 8265123224305089069100) (lf 1269787) (lf 1269787)) (node (lf 4362559519) (lf 123159664394326) (lf 4362559519) (lf 4362559519)) (node (lf 1603338648727339076) (lf 1130517867088445482) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178821)) (node (node (lf 1351717) (lf 8043645207327418089526) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8855473106447699329120) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332567638062) (lf 675614716802023432) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 864774700667502616) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 9150449851752004452406) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 8855473108646722584676) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 101164197281800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221195) (lf 1008916274136809479) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 15301640250) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901283135817486237712) (lf 1130525561656688652) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781975) (lf 936849888703545382) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 900803496814116888) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 1116998269160849472) (lf 12282405043) (lf 12282405043)) (node (lf 745549) (lf 137999044902938) (lf 745549) (lf 745549)) (lf 3195157)) (node (node (lf 85232590957989897410068490) (lf 8855473077860397006892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523358239) (lf 136353804124246) (lf 8523358239) (lf 8523358239)) (node (lf 1099008066820260004) (lf 138000118644778) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162443))) (node (node (node (lf 1204363) (lf 12080734260) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 12214845494) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1117024657439916144) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657386792662138960) (lf 828743704692031500) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 253969) (lf 15301640203) (lf 253969) (lf 253969)) (node (lf 401455) (lf 1053967664244621370) (lf 401455) (lf 401455)) (node (lf 1080987069898621072) (lf 1130500273425743892) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056429) (lf 107764488405060) (lf 2056429) (lf 2056429))) (node (node (lf 810731505810817156) (lf 8855464059666025971736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 8265105225299742343240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105785658223678075989245982) (lf 1130525562998865952) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211553)) (node (node (lf 2214846487) (lf 109963242962996) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 131956697071716) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498697) (lf 134703329247300) (lf 57731273498697) (lf 57731273498697)) (lf 3211615))) (node (node (node (lf 4630683653) (lf 105562444922938) (lf 4630683653) (lf 4630683653)) (node (lf 11879637129) (lf 8855473083357955145782) (lf 11879637129) (lf 11879637129)) (node (lf 5167996997) (lf 1130500272620437512) (lf 5167996997) (lf 5167996997)) (node (lf 811059) (lf 909804097522712588) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 1080989262411497483) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 900825487046672448) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716439) (lf 1103469879702585366) (lf 16577716439) (lf 16577716439)) (node (lf 17248821441) (lf 1071978764487688286) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 864785690750566444) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 9150666034429723279432) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288929) (lf 134701181108260) (lf 6510288929) (lf 6510288929)) (lf 3309867)) (node (node (lf 10805780625) (lf 8855419039062914973748) (lf 10805780625) (lf 10805780625)) (node (lf 55530505183301) (lf 9150566962934502342742) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630361895557480490) (lf 1130534361507938372) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083))) (node (node (node (lf 1122313) (lf 9329164346) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1080969471201902650) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 1130485979237498892) (lf 1712335) (lf 1712335)) (node (lf 1728691) (lf 999900282681540634) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 9150404799263056248856) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 8634058116775067467840) (lf 12953460909) (lf 12953460909)) (node (lf 12691900403601495359512) (lf 1130525562327777302) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260681)) (node (node (lf 101715631349911) (lf 11543347244) (lf 101715631349911) (lf 101715631349911)) (node (lf 9150449853405433594008) (lf 1053965465221333068) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504023779) (lf 1130525563401519142) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 6644097059) (lf 981884780365168694) (lf 6644097059) (lf 6644097059)) (node (lf 14430101705) (lf 9150593986731289870426) (lf 14430101705) (lf 14430101705)) (node (lf 1080994218402152620) (lf 134706147213400) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 1026904284635267083) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 12214435894) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 9150666049822886068324) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411994799) (lf 882780299661443080) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269899) (lf 119856096297036) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 16643981370) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 1103464382010146836) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264484952) (lf 1071957877524906022) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1117002666804346952) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1130494776672829472) (lf 69825498701915) (lf 69825498701915)) (lf 3211543)) (node (node (lf 10805797005) (lf 1053936879261270060) (lf 10805797005) (lf 10805797005)) (node (lf 11732696716321784971294) (lf 126458467762266) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 1892455) (lf 1103489672657010736) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 1597587) (lf 100059450884107) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 8634058111277509328950) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 1130484879457419272) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192107217) (lf 666609716570521612) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 647179) (lf 16107266160) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 1080990361923141690) (lf 7449468971) (lf 7449468971)) (node (lf 12470404365078690807826) (lf 1103492969312894996) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105533) (lf 114361558171728) (lf 2105533) (lf 2105533))) (node (node (lf 84023517438318590189256710) (lf 9150666008041444212760) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 9150593976835685220424) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 1103473179177041956) (lf 122610245099727) (lf 122610245099727)) (lf 3195173)) (node (node (lf 253979) (lf 981883680853688372) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 131956831289446) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 16443179096) (lf 66528037642341) (lf 66528037642341)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 475147) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 1053942376819408950) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 1103492968507588616) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 720657310145576980) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1117024657037197319) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 119859653066816) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (lf 3195139)) (node (node (lf 18143619768329) (lf 981879282807029804) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 14630469708) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668560) (lf 1103475378334548006) (lf 140752589668560) (lf 140752589668560)) (lf 3457325)) (node (node (lf 15100813457) (lf 1026919679543509044) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512800755716) (lf 9150593984532266614870) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407411765419) (lf 1130525565817438282) (lf 131407411765419) (lf 131407411765419)) (lf 3162479))) (node (node (node (lf 9740205143286557491204) (lf 12885426187) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129204361732267) (lf 981894675969933370) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 1130493675819008012) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 999887084515426336) (lf 2007221) (lf 2007221))) (node (node (lf 14027202705) (lf 963853888912834584) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 8486529200181396406336) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087579) (lf 1130491477735243802) (lf 6376087579) (lf 6376087579)) (lf 3195149)) (node (node (lf 101715094446217) (lf 119858310889516) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 1117018059967332428) (lf 12953559221) (lf 12953559221)) (node (lf 15772475619) (lf 1130534359494672422) (lf 15772475619) (lf 15772475619)) (lf 3244351)) (node (node (lf 15235063971) (lf 1053942375476838454) (lf 15235063971) (lf 15235063971)) (node (lf 15503909059) (lf 8855473103149164445786) (lf 15503909059) (lf 15503909059)) (node (lf 62129856929871) (lf 1130534363252768862) (lf 62129856929871) (lf 62129856929871)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 94561892663307) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 117659958689846) (lf 12148056197) (lf 12148056197)) (node (lf 14027399305) (lf 9150639029324633423974) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913600174) (lf 74773770731528) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9887652990688889487364) (lf 14362001415) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 1026940568519524410) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 1130491477332590612) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200477940) (lf 1071957877793341482) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1243006692703223812) (lf 128653061865496) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 169328347856916) (lf 123158724870216) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909938767) (lf 134702523744288) (lf 52232909938767) (lf 52232909938767)) (lf 3326231)) (node (node (lf 10805747853) (lf 8633895980591412068404) (lf 10805747853) (lf 10805747853)) (node (lf 106115557105825) (lf 125359358771296) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911075) (lf 1130517867491098672) (lf 16040911075) (lf 16040911075)) (lf 3293521))) (node (node (node (lf 872488965) (lf 12214951990) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 8486511180285328752694) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 1103469878763061256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837136) (lf 675616915825278988) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 81605370723245044590002182) (lf 1032203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 128651317035066) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 134700107235348) (lf 14698569923) (lf 14698569923)) (node (lf 1153058959936815292) (lf 936856481612562500) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 100615582834835) (lf 819749694074175532) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 9150611991234194735176) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269340878) (lf 1130500274499485732) (lf 123160269340878) (lf 123160269340878)) (lf 3227943)) (node (node (lf 778271) (lf 123157382692916) (lf 778271) (lf 778271)) (node (lf 1663171) (lf 136355146301546) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 16845832296) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 123154631229498) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 900825483422728250) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 134699301928968) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 720658409657204758) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 98966247473176) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 128655746220096) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106505241) (lf 1130500273559961622) (lf 48934106505241) (lf 48934106505241)) (lf 3318163)) (node (node (lf 48930482233365) (lf 105564659515436) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526453) (lf 15704342604) (lf 12953526453) (lf 12953526453)) (node (lf 140752589553824) (lf 134702523793446) (lf 140752589553824) (lf 140752589553824)) (lf 3260721)) (node (node (lf 123708011454617) (lf 1053941277307781172) (lf 123708011454617) (lf 123708011454617)) (node (lf 109964384813188) (lf 1026938371241181270) (lf 109964384813188) (lf 109964384813188)) (node (lf 9224435015574619766954) (lf 134704133767248) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 1008911876090232839) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053937981860438154) (lf 109959619084346) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040845519) (lf 1103478675124649996) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1071957877390688292) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 83571339903000) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 8634112159970596012096) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066955) (lf 1130500273828397082) (lf 122610245066955) (lf 122610245066955)) (lf 3326221)) (node (node (lf 828746454143238280) (lf 131952938975276) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 1117024657037197388) (lf 1548469) (lf 1548469)) (node (lf 15772442787) (lf 138001058709546) (lf 15772442787) (lf 15772442787)) (lf 3440961)) (node (node (lf 12013887651) (lf 7379562420672666271798) (lf 12013887651) (lf 12013887651)) (node (lf 126458200129730) (lf 1080983765792981082) (lf 126458200129730) (lf 126458200129730)) (node (lf 69826438324303) (lf 828743704423596040) (lf 69826438324303) (lf 69826438324303)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 1080958476085461003) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 126456051843126) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 1117019159881777254) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856913489) (lf 6051198665889813790732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 15033171975) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488437388) (lf 1026943867054456890) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1130494775867523092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140754200461496) (lf 999895880608448560) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10268876933) (lf 8265105198911463276568) (lf 10268876933) (lf 10268876933)) (node (lf 101716973625493) (lf 131954818023496) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418639) (lf 1130514567882424352) (lf 69825364418639) (lf 69825364418639)) (lf 3244315)) (node (node (lf 103364831690892) (lf 1080962874132086836) (lf 103364831690892) (lf 103364831690892)) (node (lf 1153027620096901296) (lf 136354475212896) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 134701986414640) (lf 16577781927) (lf 16577781927)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 1053942377691824182) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 8855464076158700388406) (lf 11879637157) (lf 11879637157)) (node (lf 8634058124478159274122) (lf 1103473177297993736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731607728) (lf 792710507210866700) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1433739) (lf 1026940568519524363) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 7896107289032050409536) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 137998642249748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018081) (lf 111057654448202) (lf 17249018081) (lf 17249018081))) (node (node (lf 117657945956498) (lf 8412535047308448284716) (lf 117657945956498) (lf 117657945956498)) (node (lf 1107986675685277846) (lf 9150620998433449492552) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332690018385) (lf 1130514568150859812) (lf 53332690018385) (lf 53332690018385)) (lf 3162411)) (node (node (lf 10625612834976808763408) (lf 131953475846196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 16644030584) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 1103496271069052996) (lf 61030076604459) (lf 61030076604459)) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 128652189450298) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1008911876090232890) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1103512759717183496) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 909809594007109654) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 7896026202248525037592) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 8412679173491640680512) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 1130514567211335702) (lf 66526963769369) (lf 66526963769369)) (lf 3383707)) (node (node (lf 88520954929301) (lf 109962706092076) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 1026938369496236108) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 1103496269055787046) (lf 7181492323) (lf 7181492323)) (lf 3391797)) (node (node (lf 2617548835) (lf 900819985864540214) (lf 2617548835) (lf 2617548835)) (node (lf 125357748953220) (lf 8412724223781565628506) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726061) (lf 1103512764549021776) (lf 15906726061) (lf 15906726061)) (lf 3482023))) (node (node (node (lf 13490069641) (lf 1053947875249963072) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 128649974612026) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 1130511268005314572) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 765703203097755686) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 864774699795087384) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 9150639008433912496192) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868826) (lf 1130517866014703642) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260687)) (node (node (lf 50031738740763) (lf 8855419034664868462636) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523358267) (lf 125358687682646) (lf 8523358267) (lf 8523358267)) (node (lf 1603338648727339044) (lf 134701583630378) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195205)) (node (node (lf 55528894275619) (lf 8265006136212335362102) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 1035951068054077536) (lf 48933703852101) (lf 48933703852101)) (node (lf 110621361578709332299202606) (lf 720650713075810312) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 10200743947) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 109963377180726) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058063) (lf 101164197412872) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 352267) (lf 109960491941960) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 15435874362) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298487312) (lf 134699570495500) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781943) (lf 101166210547750) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 10201169944) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 13422395464) (lf 12148170915) (lf 12148170915)) (node (lf 794701) (lf 1130534358689366042) (lf 794701) (lf 794701)) (lf 3227925)) (node (node (lf 14698111123) (lf 9150620983040286703660) (lf 14698111123) (lf 14698111123)) (node (lf 8523309111) (lf 14362329174) (lf 8523309111) (lf 8523309111)) (node (lf 1099004218327990436) (lf 1130534359763107882) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195211))) (node (node (node (lf 1335435) (lf 1080962874132037643) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 963870384271835190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1103458883646619656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138928) (lf 7231790286609372577804) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 1117018059967332410) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 134702523645972) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 1071964475802632260) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 9150611964845915668504) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 963880279876485192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025195735) (lf 134700912672800) (lf 123710025195735) (lf 123710025195735)) (lf 3244321)) (node (node (lf 270367) (lf 8486403092794760036404) (lf 270367) (lf 270367)) (node (lf 1597507) (lf 136354743648356) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 138002266783818) (lf 66528037642343) (lf 66528037642343)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 5100748807) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 1035927978309894198) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 134702523547656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 76972793987084) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 125352782102539) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688749) (lf 12885524544) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967038103) (lf 1130491477466808342) (lf 14967038103) (lf 14967038103)) (lf 1157561459784024256)) (node (node (lf 18143619768341) (lf 900814488306401324) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 1080973870188331080) (lf 12416639157) (lf 12416639157)) (node (lf 53332287299617) (lf 137999715991588) (lf 53332287299617) (lf 53332287299617)) (lf 3375405)) (node (node (lf 12953329817) (lf 8486529193584326639668) (lf 12953329817) (lf 12953329817)) (node (lf 11953832472922519257092) (lf 8412724221582542372950) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407546245323) (lf 1130517869235929162) (lf 131407546245323) (lf 131407546245323)) (lf 3391851))) (node (node (node (lf 9739988966106397196292) (lf 900825483422728199) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 1116998268757737530) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1130488178260787212) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 84669375381530) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 819738703521300504) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8855419045659984740416) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987383320) (lf 134700241584150) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293449)) (node (node (lf 101715094462601) (lf 981879282807177260) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840811) (lf 1117015860944044108) (lf 3959840811) (lf 3959840811)) (node (lf 15772459235) (lf 134701315325990) (lf 15772459235) (lf 15772459235)) (lf 3359035)) (node (node (lf 11208532131) (lf 1008906378532044854) (lf 11208532131) (lf 11208532131)) (node (lf 15503843529) (lf 1008926171754922074) (lf 15503843529) (lf 15503843529)) (node (lf 1957999) (lf 138004682096728) (lf 1957999) (lf 1957999)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 83571339624459) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 981884780365316150) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 1080989263351119972) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080995317913796814) (lf 882780300735184904) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1400971) (lf 123154631229516) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1032250) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595529) (lf 1130485979774369812) (lf 132505178595529) (lf 132505178595529)) (node (lf 206716307161192) (lf 91266445148198) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 109959619117128) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 1130496975696117792) (lf 69825498701911) (lf 69825498701911)) (lf 3227927)) (node (node (lf 12684894363) (lf 9150666019036560490540) (lf 12684894363) (lf 12684894363)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 1130511270421233712) (lf 61029942616103) (lf 61029942616103)) (lf 3211601))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 8855419040162426601526) (lf 15503515811) (lf 15503515811)) (node (lf 129206509461699) (lf 1103464381204840456) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507191877809) (lf 8191020978444014092300) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385055) (lf 16643981319) (lf 385055) (lf 385055)) (node (lf 385063) (lf 126452293746746) (lf 385063) (lf 385063)) (node (lf 14698602707) (lf 1130514567077117972) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 12348883032) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546404981246148614) (lf 1080947481909264408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 1008916276150272072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008928926708973774) (lf 1103475378200330276) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3227941)) (node (node (lf 6375596059) (lf 1008905279020564532) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 134705074077790) (lf 62129454227529) (lf 62129454227529)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 1138746) (lf 13221568645) (lf 13221568645)) (node (lf 12416589961) (lf 9150666024534118629430) (lf 12416589961) (lf 12416589961)) (node (lf 5436448781) (lf 1130514566271811592) (lf 5436448781) (lf 5436448781)) (node (lf 2007251) (lf 828753600833699860) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 131949851967495) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446929) (lf 123158187999296) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769431) (lf 1103475377260806166) (lf 66526963769431) (lf 66526963769431)) (lf 3227907)) (node (node (lf 48930482233367) (lf 1053936877918699564) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 15033172044) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709957996704) (lf 1130496976098770982) (lf 123709957996704) (lf 123709957996704)) (lf 3178801)) (node (node (lf 15101075617) (lf 8855473082258443518004) (lf 15101075617) (lf 15101075617)) (node (lf 125907571876035) (lf 8486529212276024311894) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444023324234498250) (lf 134703731245130) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3260783))) (node (node (node (lf 9740205143287027277830) (lf 12886040640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204227498147) (lf 1035937872303685690) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 1130494775330652172) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 828753601907441700) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252833928) (lf 981868287690752024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 8634103152771341254720) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586587) (lf 1130493676758532122) (lf 6107586587) (lf 6107586587)) (lf 3244301)) (node (node (lf 101715631349897) (lf 123156845821996) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559213) (lf 125352782102604) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 1103478677137915946) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 11476983971) (lf 1080963973643714614) (lf 11476983971) (lf 11476983971)) (node (lf 15503909071) (lf 1035947769519194202) (lf 15503909071) (lf 15503909071)) (node (lf 69826572574823) (lf 134706147213416) (lf 69826572574823) (lf 69826572574823)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 900814488306286603) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 119858981978166) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 1053968765098475622) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080995317645164718) (lf 5534689831825006821388) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9887797105876965343236) (lf 14362001419) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 1053962166686400570) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178546321) (lf 1103472078591655956) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153058410315284664) (lf 93465468403754) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (node (lf 169328347742228) (lf 125357748158536) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 138001058627616) (lf 69825364451415) (lf 69825364451415)) (lf 3490073)) (node (node (lf 12684894349) (lf 9150404814656219037748) (lf 12684894349) (lf 12684894349)) (node (lf 106115288670369) (lf 126458870415456) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007335) (lf 134701986283568) (lf 15504007335) (lf 15504007335)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 981884783653765174) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 8634085132875273601078) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053955576127045770) (lf 1130491476527284232) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837104) (lf 738667311682322444) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187979) (lf 1138814) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 136347898544186) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1103503964429336596) (lf 14698569875) (lf 14698569875)) (node (lf 8523735135) (lf 999906875724726340) (lf 8523735135) (lf 8523735135))) (node (node (lf 118209782161559) (lf 7084369473998944649260) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 1026930674659786824) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610177982670) (lf 134702523777060) (lf 122610177982670) (lf 122610177982670)) (lf 3260711)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 15704506474) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 134706147819630) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539301))) (node (node (node (lf 11074183301) (lf 125351036928011) (lf 11074183301) (lf 11074183301)) (node (lf 101166211170440) (lf 105558217064506) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 137997836812296) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 828753600967917590) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 819738698957897752) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 131954281152576) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882073) (lf 134702523662358) (lf 66526426882073) (lf 66526426882073)) (lf 3326211)) (node (node (lf 48929945329673) (lf 8412580083304722071596) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 16107044940) (lf 106115288703129) (lf 106115288703129)) (node (lf 6913040483) (lf 138001058676774) (lf 6913040483) (lf 6913040483)) (lf 3309873)) (node (node (lf 123708011454609) (lf 9150666023434607001652) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 8855473100950141190230) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444022773874507946) (lf 1130525566220091472) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3375473))) (node (node (node (lf 13490004101) (lf 1035933474257108999) (lf 13490004101) (lf 13490004101)) (node (lf 1053936882281627786) (lf 622650) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 1130500272888872972) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 90166933520420) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 8855473088855513284672) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 138001058578458) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 828750302635278472) (lf 136350985551916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548461) (lf 131949851967564) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 1130514568553513002) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 15235113123) (lf 864791189114060854) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178888) (lf 1117012562812010586) (lf 126458200178888) (lf 126458200178888)) (node (lf 110621361578709332567834670) (lf 666607517547266056) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 819754091852234763) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 128655075131446) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 9150666053121420951658) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 6124985642184786214924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11611021453) (lf 15033171979) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 1053965465221333050) (lf 1433647) (lf 1433647)) (node (lf 1080978823360086160) (lf 1103475377126588436) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056427) (lf 96764003287088) (lf 2056427) (lf 2056427))) (node (node (lf 12147957909) (lf 963853891597418520) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 136352864600136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105784551419033653416149022) (lf 1130517866417356832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 103364428988556) (lf 7379562419573154644020) (lf 103364428988556) (lf 103364428988556)) (node (lf 1153027620096901280) (lf 15033417824) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1108016365720846502) (lf 138000521297968) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211609))) (node (node (node (lf 2483134469) (lf 1080963973643681803) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 9150611981338590085174) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 1130494775062216712) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011597390000) (lf 936849886958714892) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1695883) (lf 119856096591962) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 8043681241621995257920) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315822102) (lf 1103512760522489876) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17249018049) (lf 114356189331536) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870386017198226) (lf 8633895976193365557292) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076626847213796245654) (lf 1035937873914544200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 1103496268921569316) (lf 53332690018337) (lf 53332690018337)) (lf 3195179)) (node (node (lf 10625756950164884619280) (lf 136351522422836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 8412697199984778100822) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 134703328460868) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3228009))) (node (node (node (lf 73735) (lf 131948912001031) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 1026926274868150330) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1130534357481406472) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 936831191771381782) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 8412535036313332006936) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 963875881829974080) (lf 12953460911) (lf 12953460911)) (node (lf 66526426767385) (lf 1130517865746268182) (lf 66526426767385) (lf 66526426767385)) (lf 3178761)) (node (node (lf 84122774184073) (lf 8412616112101741101100) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 1026940568519524428) (lf 12953526425) (lf 12953526425)) (node (lf 6913024067) (lf 1130517866820010022) (lf 6913024067) (lf 6913024067)) (lf 3424565)) (node (node (lf 2885984291) (lf 100060658876470) (lf 2885984291) (lf 2885984291)) (node (lf 13893181635) (lf 8486511200076538052698) (lf 13893181635) (lf 13893181635)) (node (lf 16175177957) (lf 1130534362313244752) (lf 16175177957) (lf 16175177957)) (lf 3539313))) (node (node (node (lf 13490135177) (lf 105562445430848) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131661) (lf 14362001466) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 1130514566540247052) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 828759099599880230) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1053947874377547840) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331803290) (lf 137999044771866) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3293455)) (node (node (lf 10404224882845061103626) (lf 8634103141776224976940) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362526751) (lf 126458199326806) (lf 4362526751) (lf 4362526751)) (node (lf 125909316706469) (lf 138000118513706) (lf 125909316706469) (lf 125909316706469)) (lf 3227973)) (node (node (lf 55528894341157) (lf 8412580088802280210486) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 1053965466563592288) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361574202983892762670) (lf 828753600028393480) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 10201686040) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 8486403093894271664182) (lf 15369281699) (lf 15369281699)) (node (lf 57730333810761) (lf 1035953267077333092) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192058031) (lf 1071957875511640072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 614411) (lf 1138764) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 15704342586) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 137998105378828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 999900283486847014) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1080947480969445400) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1008916274136842312) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 1130493677161185312) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 119857170497674) (lf 8855491092258906521644) (lf 119857170497674) (lf 119857170497674)) (node (lf 8523309087) (lf 123159932829786) (lf 8523309087) (lf 8523309087)) (node (lf 9003074083391570215076) (lf 134702523875376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244363))) (node (node (node (lf 1597579) (lf 98964502642699) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 8412697182392592056374) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 1130480481410842632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792661942320) (lf 7453151215494289850380) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647185) (lf 15435874315) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 125352782102586) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 138001058529300) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 111063023288394) (lf 2105589) (lf 2105589))) (node (node (lf 47832447000599) (lf 8855473066865280729112) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 8265123239698251857992) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 137999447556128) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 6375612447) (lf 900818889976905780) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 15301853284) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243913) (lf 134704134553680) (lf 62129454243913) (lf 62129454243913)) (lf 3293535))) (node (node (node (lf 9463472261) (lf 9328754746) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 8855491097756464660534) (lf 12416589989) (lf 12416589989)) (node (lf 5167996941) (lf 138001058430984) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 128651317035019) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 105561572606016) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577650839) (lf 1130493676490096662) (lf 16577650839) (lf 16577650839)) (lf 3162371)) (node (node (lf 13745439023113) (lf 94563100737580) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 1117002667207360584) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490641) (lf 1103512761596231716) (lf 141302345490641) (lf 141302345490641)) (lf 3391789)) (node (node (lf 15100813465) (lf 8855464075059188760628) (lf 15100813465) (lf 15100813465)) (node (lf 97926681079912863791333380) (lf 8486511197877514797142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411962059) (lf 134703731114058) (lf 131407411962059) (lf 131407411962059)) (lf 3441003))) (node (node (node (lf 79791760533807327459983364) (lf 105562445021248) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622602) (lf 105561572507706) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1130491476795719692) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 828753601639006240) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 864774695634288664) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 981890280339488832) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 137998776467478) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 88520954912905) (lf 1008900880974053420) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959775259) (lf 1035953265466703948) (lf 3959775259) (lf 3959775259)) (node (lf 15369789635) (lf 137999850209318) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 11476967587) (lf 1026920777309962294) (lf 11476967587) (lf 11476967587)) (node (lf 15503909065) (lf 9150612001129799385178) (lf 15503909065) (lf 15503909065)) (node (lf 62129856929895) (lf 134705073422430) (lf 62129856929895) (lf 62129856929895)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 83572212875288) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 1035927976699068470) (lf 11611185285) (lf 11611185285)) (node (lf 14027399365) (lf 1117018060370149476) (lf 14027399365) (lf 14027399365)) (node (lf 1080995317913796782) (lf 936823495189987336) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1663115) (lf 136348770959436) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 981902372551442490) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353743) (lf 1130488178797658132) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307161176) (lf 792726999885283370) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29138736029701) (lf 125354526933016) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 117661166649416) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701903) (lf 1103478676466827296) (lf 69825498701903) (lf 69825498701903)) (lf 3277079)) (node (node (lf 10403094669) (lf 1080958477025542188) (lf 10403094669) (lf 10403094669)) (node (lf 4362477601) (lf 136354072559706) (lf 4362477601) (lf 4362477601)) (node (lf 13208400242012188368994) (lf 1130514568956166192) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3244369))) (node (node (node (lf 873787397950750852) (lf 100064886882358) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12282355879) (lf 981884782781349942) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 1130485978969063432) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057660081) (lf 666609717644263436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647199) (lf 16643981323) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1080992560946430010) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 1103496267847827476) (lf 14430134467) (lf 14430134467)) (node (lf 2007229) (lf 130854232637528) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546408279848181766) (lf 7379508371979579588652) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 8486529204579442917448) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269373654) (lf 1130496975964553252) (lf 123160269373654) (lf 123160269373654)) (lf 3162407)) (node (node (lf 253975) (lf 117659824472116) (lf 253975) (lf 253975)) (node (lf 14161584323) (lf 15436071014) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 138003608961118) (lf 66527500738633) (lf 66527500738633)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 119852807700487) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 1080963974583681078) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167947789) (lf 1103496267042521096) (lf 5167947789) (lf 5167947789)) (node (lf 2007219) (lf 101165002588180) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 131949851967499) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 125357211287616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348761) (lf 1130496975025029142) (lf 53332287348761) (lf 53332287348761)) (lf 3260675)) (node (node (lf 48929945346057) (lf 94566456180780) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 15301640268) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668512) (lf 1103478676869480486) (lf 140752589668512) (lf 140752589668512)) (lf 3211569)) (node (node (lf 106113677861009) (lf 9150620987438333214772) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907571875973) (lf 8855464093750886432854) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224444023324234498218) (lf 138002266128458) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3285391))) (node (node (node (lf 9731907717) (lf 963875882702389312) (lf 9731907717) (lf 9731907717)) (node (lf 783720904639398026) (lf 1080973869248479290) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1827023) (lf 1103475376589717516) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 765702103586127908) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 1053925882802421784) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 9150611986836148224064) (lf 12953460881) (lf 12953460881)) (node (lf 6107521051) (lf 1130494776270176282) (lf 6107521051) (lf 6107521051)) (lf 3260685)) (node (node (lf 720660063086346376) (lf 126455380754476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581245) (lf 1080990361923141708) (lf 1581245) (lf 1581245)) (node (lf 15504007331) (lf 1130500274902138922) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 12013854883) (lf 1116992771199549494) (lf 12013854883) (lf 12013854883)) (node (lf 117661570236610) (lf 8855491117547673960538) (lf 117661570236610) (lf 117661570236610)) (node (lf 69826572574799) (lf 138004682096744) (lf 69826572574799) (lf 69826572574799)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 11543085063) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 123157516910646) (lf 15369281669) (lf 15369281669)) (node (lf 114362699776136) (lf 9150666050922397696102) (lf 114362699776136) (lf 114362699776136)) (node (lf 1076488969238724782) (lf 5682263784414951669772) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017446539126980612) (lf 14362435670) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1080983764853276730) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 1130493676355878932) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153058410315284664) (lf 101166881636400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516071190675) (lf 136349643374616) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 126457259802696) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451407) (lf 1103489671583268896) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 87971266199692) (lf 12080070708) (lf 87971266199692) (lf 87971266199692)) (node (lf 141300197630113) (lf 128657893703776) (lf 141300197630113) (lf 141300197630113)) (node (lf 16577847527) (lf 138000521166896) (lf 16577847527) (lf 16577847527)) (lf 3277139))) (node (node (node (lf 2483101701) (lf 1026920777309929483) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 8486529194683838267446) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212746) (lf 1103472077786349576) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1085498367919390896) (lf 828753600296828940) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433745) (lf 981902372551442443) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 900825483691229248) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1130525562193559572) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 107759119564868) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 828762948696850582) (lf 8634112164368642523208) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843297) (lf 138001058660388) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 35736342700049) (lf 126455917625396) (lf 35736342700049) (lf 35736342700049)) (node (lf 1859779) (lf 136355548954736) (lf 1859779) (lf 1859779)) (node (lf 13282196226605860044872) (lf 138004682702958) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359079))) (node (node (node (lf 13221666949) (lf 128649974464519) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275464) (lf 12885426234) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 1130525561388253192) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 8191120063133374562326) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 7084369463003828371480) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 136352327729216) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 138001058545686) (lf 66526963769417) (lf 66526963769417)) (lf 3482023)) (node (node (lf 48930482233353) (lf 8633941012189639344172) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184565) (lf 16643981388) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (lf 3326257)) (node (node (lf 1008911880453030032) (lf 1080962875072053300) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1026930679425286276) (lf 1035945570495938646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177963) (lf 134704133898320) (lf 16175177963) (lf 16175177963)) (lf 3441009))) (node (node (node (lf 10268844169) (lf 1053947873035026439) (lf 10268844169) (lf 10268844169)) (node (lf 1053937981793255562) (lf 119852807847994) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523156041) (lf 134702523580428) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800663) (lf 1071946878650482724) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 8043645190834743672856) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1035933475868033088) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 1130511268944838682) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 828750302635262088) (lf 11543756844) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362559543) (lf 119861129461846) (lf 4362559543) (lf 4362559543)) (node (lf 57731139018789) (lf 1103496269324222506) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200178882) (lf 1026943868799320160) (lf 126458200178882) (lf 126458200178882)) (node (lf 110620845065368920025317422) (lf 828744803935240200) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 98959939239947) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 131953610063926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1080992561886003306) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 15033524320) (lf 11610988677) (lf 11610988677)) (node (lf 3288719403) (lf 123153758814266) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 1130496974890811412) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056411) (lf 1071953475720118320) (lf 2056411) (lf 2056411))) (node (node (lf 99516071190661) (lf 981868290106933272) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 13422805064) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105785658228184424664121374) (lf 134700912541728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293467)) (node (node (lf 103364831641740) (lf 105565196386356) (lf 103364831641740) (lf 103364831641740)) (node (lf 1153027620096835744) (lf 126459138850916) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 62129454243941) (lf 1103512762401538096) (lf 62129454243941) (lf 62129454243941)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 100064014286859) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 1026920779055136822) (lf 11208532105) (lf 11208532105)) (node (lf 5436448843) (lf 1130496974085505032) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 101164465848332) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 1026943867054456843) (lf 1695919) (lf 1695919)) (node (lf 1071953480082866342) (lf 8265042170506912530496) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14967038163) (lf 1130534358286712852) (lf 14967038163) (lf 14967038163)) (node (lf 17248952545) (lf 1071978764487606360) (lf 17248952545) (lf 17248952545))) (node (node (lf 117659959230615) (lf 9150404810258172526636) (lf 117659959230615) (lf 117659959230615)) (node (lf 1107986675685179542) (lf 8855491107652069310536) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332689952801) (lf 134701180977188) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 10625756967207516225552) (lf 12080627764) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530236715075) (lf 8486484176279750525014) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098538) (lf 134703328591940) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3309929))) (node (node (node (lf 188423) (lf 131948912001035) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1035933474257109050) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 82470352125974) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 8486322012608304431128) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 8265123235300205346880) (lf 16174686383) (lf 16174686383)) (node (lf 12691900407449987498056) (lf 134700241453078) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211529)) (node (node (lf 101715094462613) (lf 8486403088396713525292) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711688377) (lf 1053962166686400588) (lf 16711688377) (lf 16711688377)) (node (lf 6913024035) (lf 134701315194918) (lf 6913024035) (lf 6913024035)) (lf 3473717)) (node (node (lf 2886000675) (lf 12214288438) (lf 2886000675) (lf 2886000675)) (node (lf 14430052547) (lf 8634085152666482901082) (lf 14430052547) (lf 14430052547)) (node (lf 16175177901) (lf 138003608223832) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 900803498022609028) (lf 13422362631) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 24741897609229) (lf 14630469690) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 1130517865075179532) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 882806693175001126) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 7896107267041817853976) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 9150666030031676768320) (lf 3557187619) (lf 3557187619)) (node (lf 1126020317460381850) (lf 1130525562596212762) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326223)) (node (node (lf 10404368998033136959498) (lf 9150611975841031946284) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523358263) (lf 128657222615126) (lf 8523358263) (lf 8523358263)) (node (lf 130307497435301) (lf 1130525563669954602) (lf 130307497435301) (lf 130307497435301)) (lf 3260741)) (node (node (lf 10773132750418740527108) (lf 8486367065097252634678) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 9150666047623862812768) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 882806691161735176) (lf 132507192090855) (lf 132507192090855)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p36344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc440e6876117fa1ddc3f88ee091c33d241b286a50cba1944350869d207e0dec57d81f9207a08f41238341140240dc1af835d073e292447083110cda1d840e68777146a1fc476f503d9e921a9434f865d0ca21a8434e903c95f73d24352869f0cba1944350869d15f640f619d8a2b14020e740e6850114692bee32e869d15f60d145b48a0095f73d2481f8afb207941060fe8583147140f634e8a1c95f7192432e86590ca21a8c34e834106920d4411989a115f6160c579866d207a2bb281fc6490cba196432886a30d3a292c19d834106a20d1411e82331842274c2c18c150cde302481ec1fd0aaa40ee2d08ed8a07309341258cf304f633b281bc34906a6264a381c7030fea1b7a778ccf10b7633e228ccef1186105ee229846d08ce11cc0bd8f4701ae37546e284f119f505ee0bd851919fd40d634f86a10d461a747758473206718f4309503188ce0302817c2c104ad40b622d9010a05703e479a4c97992e05146634f7781663ddc39e501d8fe61cea7fdd01d1ff631c2814c69f0d3a2dac6ba5027871a0b52812c7e30e65408e6678c9f187e40860a38128a03f033c0648c26a03b0a0413e8d2ea0371c94370c7e30dc13fe60308ff8a03316ec6ac5017829606ea80ac69f0d3a1174808501380be02cc7cd8130a0232dac6ac500f81ae02ca806c69d16d5402e208807ea013053c6e450078d3e1a747ea500581a6033c61a50038d3a2bcc58085ed15f940061888fff9e5a1a327fec73d1f460b427fdc27b18d5059e0248166948f1a745258a470bda29027fcc03500c93fde3fa86ea9e8b3d141684ff5864e3d2a7f9c0891fb53fc634f80d301ae342c7758d5c9fdf3ebc6ea4fed9f5e320a7f5c5ed0bce2fc27f4c4131f9d3f9e042806103be3f147f2c2650e623f8e3fa873c9fc3011c7b04f999f321cca7efc1cd07453f7604480511fb7037c0504fd980c23f127ebc05101413f5604784369fa71bd43f986e89fa31a7455685e915513f3e3528fcd00fe05840ae81989f9b1a94023804903393f2e0478461086d3f062308fc09f931be40594fc783b209da7e2c1df04493f0e13c80a09f83022434f869d086d3efe125829301413ef601482769f77062c6884fb9839a14c27dbc58d1b393ed634f869d08ba3ece5b58d8e9f63012420981669e93022c7a44faf88de1a7c26285349bb3187c30e8dd89f5b1a744c189870be2263a7d5cb6b19f13ea6032800502510b4e06b845905a53e9e04982cf1f4b1bac7d1c7f50e9d3e86047846101813e5e7cb80b29f3f1f8c3864b018d3a2c0457c85f115e93e7635186a10c693e6e3868f998fc61be27cbc6fb1e2604a2169c0b30c3e1bf416986d38da61d527cac083010a33c27c9c0d7019e31427c8c08901413e3e69b827b1ae53e363f987089f1701947a0c0b31e821b727c4c7cf0e393e1e34e81ed04ed3e1620783d49e373c6c1674f679ece1cba7c1c1a902513e063f9872e9eff1fd438c4f7d8536079c13b4f7b81663de638c8f778fea1bda7bac72103793d567aa86fc9ee73d0439046c98d921b740324f7181ee04e27b7c2231edb1c3c3e787349ed704a40328f698e123d9e3f986dc9ecb1c8c7b1c7f50e053d86209807e9ebf118c0604f5d8112022c0cd4f5b808e02827acc18b19113d5e38881df1eab088c7a9c6d30e6d1f6634f869d0fb13d463fe87c58fee1f127a7c73701661b4c37e4f498d3e3d227a6c08b1e913d2e0ef82229e9303fc0c34f47859e3d160598f438e9a3d063f986f49e7f1a7c34e80d7059e1d3436486f5016611543ec4f3d8a6e06fa79dc69f0d3a116c3eccb6b1ba11b5e36b87d89da33b443454f398cb21944119859c9e6f08545b44f358d3e3c8604581868ff318d431e84670c2d07c6790876483df07bc0f886648db71b6c3fc4f33826a0cf2798c2fd1e5f1a3c1898f2d8fce1d6e3fb875a9e5319ac7944f2b892a030236dc6db0fca1a3a794c303063d0d3634086670d7a0d3434b4f278cce1ae43494f258cda1a3a791c1eb005d1d8e3fd87629e431fec3ac471585f60c4a36cc6d90e293c7e33386929e3b07342a9479b8ff61e6a3aec7eb0eb90b8617a82e1018119ee33d84cf024e12ea3eac2b904e1128e35b86230ff21fec3ea4499893202e42514ef3803a00ac1e94b71898a12fc0844b6f87663bca5b5c08f08d20ecc21d4b698cd60d4c1b5831c96cf2d9c5b4859f0b562dc25b4cb730b422dba5b3cb6b16d216945b3469b8d761a6a78dc72f1e331fcc3a64f1786da1aca78ac3f10d060fba0b3c0e102ce01fa789c7cf0e1d3c4605e802e83d707a40f586649e1f11a41f74f0d8c6618f4785c2b71e1311cc0604f078ca6197c2644f058d7a1a6a781c67d0d31121622a84849e03139c7758ef08f431fcc3d04eff8a923bf623284a09df71a745594ef981ce0bda77bc7f30f153bd615b86149de7023c23484328a8f151c3594ef1989a13c462b4ee5811e0eb47724eef88c6103c776c3ab07e13bae2a484650a613ba6231841307e13b9e072841500fd3b9623084329dc7118c20983ee84170874105802e9dc319cc76fc4db0d1d3b761b786b29db707b41374ed98d1a15ec76bc7e70f5f1fdc3d74ed58b323b1a769c48b09260302768c7e51d9f1fec3fc4ecd8ce213543474ecb973213345c04ec98ce61a3a763c1ed057208e2762c2c905052d9623d847f16c9) (ReplayFast.packedGroup 6 0x4e4014827719e20a4c7f382111a061684551426799de01841b28cf305460974352869f0d461a744c38ceb10f63bec54a894d10b62164530837f13d6262467a87370e660d141a787a90fc6266447786d10e7e099c6788277005a07640f3829b0326323c21c8a7b021e043467c841d003121ee4c38ceb12fa33bc1b28cf304ba19743288aed06720d3c43d80c3019e035c06481d7186233ec6328fcf01123b4a43dcaed064e0184151869d10f60dec1bc88c913121cdc39787a90fe61bf43a682d10c322bcc46380b295e71a7422980c10c2603a4682845919f52626030869d131121ee030869d10f60b3c3a887e30e6626267a582231f8e33c24c3c97d19de01841b28cf30546097434f869d034a0e3c069887915c62bf47a3851713033ebc67f497d99de1974328869d19820d041948aed13d524f611e829286cb09741b286490cba196432886a30d3a2bcc49e82e705c62bb44be837b183e260419c823b0466340c2c18c150b3e30224c0c6490cb21a8c34e824706a2340c2c18c210b5630224bec36515e624f41718aed05ae0b9c32e865112fa08cc19c89891a0525f634e860f2006341249ecaf306ca192432e86590ca21a8c34e898b06f60e144ab893d05e20d244c38339047608cc68185831302167c4be4af386ca1974328869d1e923514120834120722bb634e8aed06ee3b7a576c69d149628061bd8a0093131a7432c8649048e1a8c2c18989048219444ab8aed05ce0b5c57c859f0ff22bca4c4c2e306be0bc44c3897d0b5626226a2cf4906ca1974328869d0676351481cc2e3206f262c1c2893c9a8b1974328833b06ca1a746a28a011dbf0e1457e4d458cba194419d83650d3a0dec1bb8a4a86cb1974328869d1df6253417382e3155e29841b28f491a8a0cec4c94d458d3a3bec32e865104820d044c947f98b3a11c430943659df6192432c86a30d3a0dfc4f58cf5048e0d446818583156216ac551425d86ca097477d86490cba1964351869d0ff233d41238ced0b062a8c0fe899916d20d1476f47f99df61974328869d1e921fe419d89eb1a8a3f5e1bf8a609a8b1a7442d869f152a3bec35286a1073a0b7417882ef155e03040e68a9d0a1636bc2328da908fa29ea3fccf491df6192432e86590ca21a8c34e8241048e0d042c189eb15460dfc530835f06a60bc455889991a8a2aba1b2c25d1df6192432e86590ca21a8c34e83651e923f5c3fc903714c20dfc4f58341068a08f44cc8d330b0607f4551503784f21d946b78f4919a63f5c35286a10d3a0d241cf89eb207a0ca411e8d508ff33f5c13c87650d3a1a9435087f914c20d241af835306ba0e7c4f58ab1133223bc17d818b039a3fec54e81f91dc23f6e79683108ff33d2477d865d0ca21a84351869d05922abc1bf89eb068208cc11787f89faf3d2477d86a50cba1944350869d07360cec76fca6113270dfc4f5436599ea33cc12e869d10b609e44c980b706ca33b413d828119e2319413a801f01412ff60e6839e86cb097467989930d3a216c13c823d049630c4067836519de02fc67982a30d3a216442b8efb19e20afc0ef82690e7e1cf43f187f50e661d3c7a58fc506fe162c4d0c2d50c3218324c9c2a30d3a097442c885b10ae3bec13c827319e209ec81c8ced186208f40678cef1a06077c134873f0e7a1f8c3fa87330e9e3d2c7e2837f0b16163416a8d050c32183a494c2fd06211d96045869d12510d960f3827484bb09e435286a10d3a09741b2832706020e141bb88c915fa1d94678827504e600a40f682b319de0e6c194835d027233023b2c69d119209e432e8bfd16d2274c3b2892984ea23860148f348ecb192432c86a30d3a2384697436584ba264c3b287fb0eb209e4352865d0ca21a8434e89291dbe0dec4d0836501163d2419d8a0107360b741398d729dbf097481f8f4906c9268632486590d461a7476f8349068a268418881f90b063f5a76fc6490cb21a8c34e8a01206e0c440fc90409253097432e86510d3a24a24c9c65d0ca21a7412e8369060224a617e83651e9240fc1bd8929132608f481b83411401264e7a4808b0d4a192434f865d0ca21a7419d8993063e03e40c349298cba194434e8929206e2da419d899292531a94324865d0d3a2684500834506390d9613c869d19e2023413a8273003e079c05b82b319da33cc14080a118c9097613c825d06ca3b7c494837b208633d481c823d048e30c46778d0319e601740678f4b04fa1cbc63287f3011201443a682d50c423f6c67d504399da33d432486590d461a742c18fd7140228e40fe90369faf0d241a289a103fa2bb2494c6490cb21a8c34e8a4b1fae33b482183451251410e35286490cba1964351869d063a24a27ebccf50d3a232413c8247069233cc57e827d071e31947eb8cea9dbf0d9413c86a50d421a741c2837711922bf476f8cf5048e33cc1cf827d18ca3f5e06d8fd69dbf192432e86590d461a746768b691253274c470c1fd0b0630221b2c3650d3a23841c2837715fa2ff44948ede9a8b07f42d58d4492531a741ae89290cba2da44e98f490116192434f86590d46061c07c903d0b0630240fe8c971a0d40f612d839503163fec63a827f1a653b7e35286a1073a062c63c827f1a6d2ff634f869d17e21a943508afb073a07342808bfc95f707e435286a10d3a091c1af835306ba0e7c61089d31252)) (q (ReplayFast.packedGroup 6 0x42e485dc2bd208142e623981ab212e42cc7d790af1a9a35f466790b7829e42d61948f6aa1670a8c1568d50a1631a7c2398535096e06ac0418faf215e35348568ccea15f1a84351869d0576184c84f863ca12f1a7c2398535096e14c40d580830d421a7416082b70c2618b47d7855301ce03040468d751a9a425c66782ad08aa42b607a8329202513ae34f869d16d613aa557c5f1155d2bee1598afaa157023c23080eb018142a60198096a14f0e546d24a9f9b8a1a842a88d1b0a7e2a7a82ac05d0d3a023443c82771ab200b40ec81e7055e34ec05980370dea3d3c3f9858b20a94296370873e89d713ac2778dcaa0f7017434e887904ee358c0f382ad20f63502851c0cf018a31d2850c78b0905214e29f8852a0d331f414b827d20d1427e35286a30d3a023413982770182079c84e506b80ba41aa7aacf550165427606f829aa137185c84cc58b1e9d41ee059803720f53f066bf8c711af213c47e08d74a12f35bc3168d78a12b33a407a83670305424e66d9091a0de10a281fc6b5207d423e37f80b2a11b338c2788cdaa11737ac27887d8a11333a422e8cdaa10f28e48209082a10b28e48209036a10740a422e8d84a10340a42788d7ea0ff1ad41c5507d816641ee37a87f30dba01a283cc05d029604aa83bc17b1de23412214c5bb085140de1549036a0eb14fc55150738dc21e3a838c5bb15f9410634e9040a0df0aa41b38015002e060c211826895fb13bc54a45ef8d3a17ac2f78afc92af052c4ab506d8dea02ca835c00700d141a61c783671285419e7ca8cf103be3d3a7d5c69f0d3a116c7d5506581660e3c7a1cf4305a9418e1b38a90a0c30ac41568d6aa0bf2dac6e5505d871e2b9a82ac6dd20a9416e34f86b506ce13ac54c50598b762a5282bc4c907ed3d3e7a782249f0f1a7c34e845d1f0d3de67bc80b2a0ab0fc41fc80688fc31fdc3f086449f8f1a7c7e3837706fe2a624fcc69f13f22b9c1c28a58a0930174824505386ce0e22828c6e10ea1413e1d583eea09b0334825c05d00d9412601b8064a08f052c06682a11ed541166c28a351a91410e02e8f8a8d93017436450418b32185a81fc5bb1b9540f6019803518da063c64d503980ba00e42028066a05b1a7c34e902ca06f0ac46c25003871e0b527f2c53f090d3dae02e8fa90f521cdc1118013000e3daa7d4c05d0dca1c447d44f3b88be3cea7cccf99044d3f1e34f8a2f06f6278a7c3cb6b1a353de637d876d8f9e1db27b9c0b31ee60702364c6c90de93c6622d80b29df70ca46694ef79f3e1c6a76fc73b14c13b0e37e82631a8b1ea43a14d21856e185a604cc091a0928d60f38a3498130d9c6c2477d8fc61df257dc0890d3a0a241394af99fa602ca579c6f701652ac61b380b31ef205f2551c0b3090e3bdc37a4a9d856e18ca524c3671add28e604688788ee71dcc1c84a358d3a0234143827493a7406c0dd4819907220624ccca43070a30623fcc6590ca21a743fc499380ba0314049806713171b84376498986ce098a4c3c08504c526060aa814f191925f6159827690f31a7443c47678fee1d9a4abc05d019a068c0dd81291f3e1c9249ec7950ee21bca464c7430f521bc243dc1d30aa51dce133877290f307b415c82768da31ea436848598f9e1bea41cc839198a055c6174839829e053461a481999c234840a58c548fd318b4309441d8cda1a321b2cf9f0e7d099e3f587e884bb1bf4059422185fa0c4a0bdc25d06ca05ec7a4841d0d4a1a7c32c86510d421a8c34e881910720884133839b073e0d7c1a98187031600a40e68297053609dc11e8211017e0aec2ce85310c6a216443c89d314960bf457d487990b21a7c34e83851456292451a8a391482291c28585a11d85216634f869d1df62a545588a9d15462aa428585a11bd120e620e86a50cba19443518341067608bc7c3823d06920a4c43d4819883a1a9432e86510d460e3443d873b06820cec1178f8712791cee1c6869d0e7505ee34e881902f60e3439dcaed13263bea0bdc25d103208841b28cf305461a9435086a304ce0e6c0bd8cf11f2a21641498cef0496077c6188265019e0b4e39d8f19059d05ee35086a506ca2064133839f02f633cc12e869d05720aec6778d0500c2255c5da82a30d3e1a741c283870d6a20e467f82d31dd633ea133c69d04cd20660bd836519e60a8c12e865d0ca21a74193822f19de0ce41a080610692206415d8d0510f233ac1c78afd0d6a260243ccd0519e60a8c34f869d12ae232457e83870d6a33fc7758cfb10f20b4a4abcd0519e61a7c35086a30d3a3bec35a8cff1dd633ec31c88ef8c3e2aba464c69d06f62ed243dc69d129a262c1bd8956903301846788f9503be3f947a5417b86ca097440c817b19dd206620e86a50d421a747c38859103225344c5837b12ae0d241cd48198d4a1a8c40c48598d4a1a8c1108819852608f467a426795da2982110c69d206e25320bdc25d06ca107435286a10442099c1c6839b073e0d241af835d02f5107635286a30d3a02340448297103105ee030836519e60a8c12e869f0d3a107442c8a4b107228ac4c4872f0fe61d3416780c301ae030467d817b1dd6341435a8cfe90b310741b28cf30546097435286a30d3a0e14194898b1842330409c802904ee33c41498fe70422340c2d08c08883b0d9467982a304ba1a94351869d129a27ac55883291982) (q (ReplayFast.packedGroup 6 0x6ac40c845317ea14c482a853716d63ebc1a090891f8e20e480a8329145e17cc515483980c61a7c6ee90cb1bca3bac38488391a521fcc8704bf58d3e1a745fa8f3b1bd6117482f4bf588a61a7c34e82b70c262dac3168dd508b6371240cc1ab086e020c02e8bf520aa418405986f90fc61c348648bf5002e11bc0d5808300ba10dc82a906101661bd43f987210d3e14c429b8535096e141c031865d0ca242b48678eeb1f5e0d0466288191f8e070281fc15703792fd60d5808300ba005c84b909920c202cc37d87cf0f4a10dc34f869d16d6424c5fa8367152a40fc54c4bf597ea43966ea8d7f213703ac83d4bf5835610dc34f86b521ce22f428f909b01820acc21b869f0ca21a846be8f1f099a2fd284dc1790d4a0374073819aa1331a7415b86130c5a0bb46ae8d79055a077c84d50978356005c21b808300ba1a7c34e80bd017e11c483080b30dea1fcc37484631baa377435a8a9906ce35e486b8273006609e404950938356020c02e80b30dee1fd438c843721d535863fa8784802f005c21b8d6108b2115482a87d89ac306ac00b8475086e020c02e869f0d421a746b085350a6212dc82a906101661bdc37c87f50fc61c6439e87850e1a432c8648b6b1f5e42b484985532182039c83dc08d0566030282ac69f0d3a0adc5b590c3212e41161b388509ac311bc00b40098012109200bc01714d71a7c34e845708aa417a00bc1ab1ac210dc041805d0d3e29ac83080b30df61f3c3d280171ac635ac35a8a99117a147c1b3853f1a9a342c1598a8f81ce030200bc69d0d3e2dac04181ab00ba02cc37b87f50f0a10dc5478409002e41141b38a9920aa3792822c6fb0f9e1e9437b87f50f0a06ac21b808321e2411200bc3f9010606ac02e83a5002e42641f84a8f8dee1fd438c81ab086e020c87290e9151d415621490f2951f1a7434f8b6b0df61f3c3d286f70fea1e140d584370106411487786b50a3e14ec6be82b320aa0bb4212847d17e529ae0d584370106017434f869d056e184c30b8b6b0c32162c176907b21ee358c6b38d4d08160aa41b380b3153229ac37a83e70fe62a3c3c5850d090d43de0d584370106017434f82ad01661bdc3fa878521ea102c6e78d83084a11041b38c8710a2037406050f580ba02cc37a87f30dba01a40038f4ea0f706ac041805d002a41ec6a690f5055202ca176c69d011a09cc17680c0a1eb10dc04186f70fea1c640bf507b802e06ac041805d055a3d3a6b0c453086e020c02e869f0d3a06ac238906101661bdc37d87f50f9e1e143d28b6b20f643b46b090f106ce10a454c90f38d6a372a878c69f21de1ad428f847916c143be6e58d7f084a2bec2208c829ac3017421b847108a6020c0d59061016643b437d87cf0f4a358483d840907f21be43f18733074a005c87784b707e6162c11250ef8356114c8738dde9ac306ac2298d631ad61ad428f853b1ac141ee34e869f16d61bdc3fa878508ea10dc35086a321ca43b483d86b517e22ca41f28bed0bce18cc5f9507b8356114c05f80bd086e020c83d50ed8dee1fd438c81ab086e020c875d04521d30d9c0c0507ba0f6372c2148d7ea1cf1ad429150e58dea1fcc36e8008a0c711d43508551086e1a7c6f58d29208a14fc83150e388ca0302870c721038143760598f9b02553f4634f869d0877023c21d4ab38c321a7455985ed09d73f44555443789d61a7c32e86510d3a10dc06180cd019e031406890db21b20d9c86e808908de437c80390e11dd6346c6858faf21a20d046628d29065216ec4f550e18a0e1974328869d1b8a3fbc8678d5d06820ca486889eb0b76377286fc2b50181437634f8c7f1dd6319a86dc69f1a223bac6c950d98d3e435c7758d0d15f6319a86bcc7f15f635e253dcd8515f6322221bc4eb0d3e1a7421b8a7aa17b1a84351869d08ea11643ec9033857a40ca804c3ff090129ee85e8367035613ac041805d0d3e40242298535096e29ec7d78cdb1b9203d40a7812b21ab1c343f1871b02f929ee85e900906ce106e34e841b084229ea869c38f14c1434615b90c280db01b480d81c0a01342f415481ab09d6020c02e869f01661be43f1870d09de3ebc2378cdb0a6a03d425b90090255432e34f846f0a6a12dc02e90cb01ea04ac0a78de4a19f3fbc66e50cd80ba4262865cfaf19d142b60d580832159426e02e869d2135002602e800900d142fe23284731bb942f6275869f0d3a42f421bc08f08d610da85ec1ab09d61a7c85c90bf217a116422e90831f5e3714046887921123bac80a83291a36411c6c782b3218542f685f82b1035613ac041805d0d3e02cc37c87e30e1a42f451c8faf08de333c29a80f5096e04ac0a78d7ca17b42fc15880830356017405986f90fc61c34275869f219213bc7d7846f217a336a864c05d0d3e3ebc2378ccb0a6a03d425b812b029e3582863c05d1df6365c669814f025d43160ec8f4ea1871a7c350846f0a62030407580e70aa54306158808303561a7c6a68faf08de42f466750bf89d642e434f865d0ca236146e8808d10f235ac85f845508423ebc6ee834119d23bac39d80f50652255c69450bf9b0a023443c8d6b20c206ac041869f1f5e11bc67490bd8a6a03d419484b72025411637c87e30e661bd43f986dd1b0a023443c8d6b20c2017434e90450566076c82482770446050c0148327065204e467450b988e6) (ReplayFast.packedGroup 6 0x1fd438c878503563faa3c2cdc3001206ac041805d08fe005c3c28a39054602cc37d87cf0f4a1be43f1870d086e1a7c35086a31b0a43ac803853520b21ad431a8d83203318745f950079b0a10dc25b906321ce41626e1c0090356020c02e847f0f0a0a8c05986f70fea1c646e184371fd7020c8744dc3947235e423390ba8f0b06ac23f808300ba1e1483080b30dea1bdc37c87f30fea1f8c36e874d0e321ccc6e184370012096c87590610d3e1a741b38a95200e3fac80c8d6a9fd706ac041843706ce060c00280ef0d3e2a6402e8f4b1f8a0194193906f028604e484a4fb38cb219442ce4dc38356020c02e878520c202cc37c87e30e1a005c21b86a10d46370c6b590c9212e358a6e1c0090356020c02e878520c202cc37a87f30e9a11fc00b84370d3e1a84351869d1fd641747d9858b1b8641bc5f885e70c6a2fca837c69f0d3a17c42f690931529370e041805d01661bd43f986dd20de3bbc0348dc30806379282ec78508fe002400b84370d4a1a7c35082bf1b0a43ac86090590d6a22f406080e9073e41746864feb8d3e1a84351869d1af218e46ee8fb30b163fac5f54fb3811a02cc37a87f30e9a1a7441c8f4f064e07647e3827504f20b3a515c27504f23d123c2c1ab0f0a0aa4041805d01661bdc3fa8719086e43a24d0c05d01661be43f187330dea1fcc3a6869d1e9643341bf89a08f0b06ac238847f002e0a8c85790871b0610346be447f8012005c6c98437010601740d58fb31b420ac405986f70df21fd43f187190e7a1e143868a2b08fe28e48488d6e88ff118c6d081ab086e1a843518d5108fe366484bc6b50c6a1a7c34e8bf10cb21944844cbf30bce40462ce8bec9f67005c0048d9308ce42ec00480171b26119c0d584370106017485980b30dee1fd438c90af14920602004c017086e1a7c32e86510d3a0024229845908aa29ac3ec90bd16d63ebc6ac90b90682336c5fac3670652278a515c69f0d3a3eca004c475002e1a8435190110c7210dc041805d0d3e00245fa9089147240dc0d580b30df21f8c3868a2b0c3e410454b905906ce418c29a4a2ba022422451c90370106017421b8475002e1a843518639035602cc37b87f50f0a1cf438c86f50fe61b740bc869f145542260d5901120c2020c02e80b30dea1fcc3a6800908ea005c35086a30c7210dc34f90890c3e2fcc54b909386f60b52844d01120c2020c02e80b30dea1fcc36e906f00d210246f2506f8106017405986f70fea1c6421b800502fd2fd6808906f147240dc0d5808300ba02cc37d87cf0f4a1bdc3fa87850e7a1c6437a87f30dba28e423a80170d421a8c8088639086e05e434f846f20b22fd4515506f835640440049061086e404423a80170d421a8c31c846f017e02f434e906f04ee09cc0ec8279211235ac8208d62a113020c02e80b30df21f8c39984371e8e088c1938fc6a0df020c02e80b30dee1fd43c2873d0e321bd43f986dd08ea005c35086a3202218e421b81790d3e41648208a2b8fb23614604906f14562a5c23d8424a0831a7c30f86b517e5002623a80170d421a8c8088639086e020c02e869f0d3a368482081ab16d60ac404688791b1e02cc6a886f90fc61c34849847f1b321ad4844800888ff1a7c29a84c5096e431a004c1ab0106017415880b30dfa1ea43e886fb0f9e1e9437b87f50f0a1bd43f986dd086e1ad428f85fb08fe11f40045093802e023443c8d51056206ac21b808300ba1a7c34e80bf08de09dc6cc81d90d6a3d3c844cbf10bce2fca808c475002e40442389032a02306ac23a80170d421a8c31e808300ba11d484482a301661bdc3fa87850e321bd43f986dd08e210dc34f869d0c1a424c1b38a2b03062a5c00a801308f643342129010a12711d484484710d3a184c15d90870816360a844c01701061a84351869d035611c485790bb1ade354485981df219a18f430650338d421a8c34e9032a10f020c02e80b30df21f8c39986f70fea1c6437a87f30e9a1b7421b869d1a9a43d4034858b000a001c3068183044618641bb82d4945710dc041805d1455410634f869d1492368454a8a990bd22a5a5f5c69f0d3a2fcc5f785f117d53e668708da0802f005c51c82b51f32114c84390411e7610dc34f908920b142168038dc49f3306ac7cc8017056a28e421b808300ba43ac820908501661be43f1870d212643b434f9096a1db1a7c6c28d790d6a03ac45e80c0a1d711bc238909921964164870c69f06ce1ad454c50cb88e2118c6ee509988c635e284bc3671532214435a80c101d637727ccc1ab1f3141562a985309f333e6400b82b50106017484280b30df21f8c38690552176424e15a8a39086e1a7c82c853520c642261b388512185418e25b805d098a333c6be80f5029e04aa82cc69f0d3a35fc6f58b6b06ce41646e55055810601747cc8017056a421405990551f3242ec00b50559f32005c15a8a39086e05e434f905501ce030442888bd0d6a302282ac6fb0f9e1e942838017147210dc34f90630d6a2a6428f83670a7e3432445c44111153e660d58017147211c481b808300ba02cc37d87cf0f4a11d421b869f0d421a8c34e90ed17ea3e641b38a95153217a43198a969f3311bc6bf4bf594721a7c35a8a990a3e0d9c29d8d7c9457060c002806890733e640594819854e3d2a3f4c69d056e1fa200bc017086e1a7c32e86510d3a)))) (q (q (ReplayFast.packedGroup 6 0x3bc07c82b305b614d425b88911eae16ec6ac8cdb195a077c1948147025a1c3c3e78735045216346e74f579e9235d466781af1fa5224602e8ce91b0a35ac0d783291eae3e6a16dc2b30d3e022c0c380f901de3d24004817b00ba06044488fd32052417c6ac8cdb195a077c35a8329028e27c4094825f0e1e25043e782db0e6a293c2f382289fa71a7c045818701f203bc7a4800902f60174043845d0b76353464f8ccf028e0ca4094870f0f9e1bec05980cd018a34340c58c70912300240c0869f0116061c07c80ef1e9201746c28deb1f36021479d870f0f9e1bec44880b29f331a746c1808d056609cc778c2e50181224606680c511211f76352869f0fb9360e0049076886f00240bd869f0d3a360c21b8a39219642642dd8b6b08c6371221bc0091b063bc40c080bf017a11fc34f869d20c23e647a48187005203bc07c827716d610dc23188ec9f33118c67d4ef1817e02f4004817b0d3e1a7423290bf08d633ec6e281870b7600a413b8d789b0702fc05e847f00121a7c34e846f03023f4c51c90371de23d240c3802901f23e645b5858b147240dc004818101a2114c0bd805d07ca360c04280b30dea1bf43f987a90dba1f447f585bb20be373c35a861b0bf53fae068805d19d232fc6f78035028e102c0334d838d421a8c23a86331b0a35fc6c186b50c36102c5a24fd3801211bc0c0847f20c2034405f80bd0d3e1a747788f49030e00a407780f904ee2dac21bc453001205ec02e8437010a02cc37c87e30e1a3e6c2dd8d5919b629ac6564f9b80ba33a465f8a6b1ad510de22980bf017a017403184371a9a333c043832901663e6c8114ef181a2114c05f80bd001205ec02e869f0d3a34145b58ef119f228d457d8273010e33b46328279016600dc2208fd3012d3ef60d78ce919b63d662dd8cce94d70ca481048919eb234a223fc785056e0024352869f08e22244238847f056e00244458fbd1fd6430c5354fbd8d3a0adc7de86129fd71a7415b84710c26185c2c5847f0f0a23b4004805d0cba194486182ed05c206044fc83411e9233bc156906691171a7c0458089011e31944458cf89f7b0bcc86f4f998cba194411c82410675365e1568d4c88ff1e1415b80090d4a1a7c238847f112333ec3eec08b030e03e43ee80c088ff11c485d869d056e1e1447684710c2e162c23f82a904b600240bd805d0d3e2dac6cb808b19de33e422a841f108e22441c390669b2f1a7434f878511da11c45b582b70c26185c2c5847f05520214004805d21a203040c08a6b01ce02cc37a87f30f16365c6ac8dcf081643d26cbc6190f0a23b4004817b083e1214241840b1bd214fc69348ed8012033406280d11a3a31fc0c58cfa90f300d43f4c14700c911fe3c280090d4a1a7c23f8a3919e2022c0c380f908e2437c3eec0dd01ce067a3c2c4670fd111fe23f82b700121a7423886170c26162c17690291af233c46a68d83010e115404582ad0816430c0c090f488ff031406890d6886f002434f869d19f235d47de8186830306bc0d98ce31e9233fa004c00901a2033c066843703021e1423f90db1f32366223fc78504b610dc00480cf018a03440c0847f019a1a7c34e8367152a2dac3ee90e10b7641647758d1a8fbb1a7c00480c3086e1e141b38851019a03440c080cf018a11fc23180c105be0b7454b8a590c4e1f743bb877507211e1621b8009019e03440c080cd0d3e1e1485190db1b4235bc0448d9910f21ad46a888ed1f6e2fb2476c009019e1e140c090a3011235bc43c8fb28f0b10dc00480cf018a03440c0847f019a43643c28a39056a35fc23190ec8f0b002406280cd01a243640c08a7b086e030c34f86590ca21a743c290e50d6a2fc445e80c105be42223c2c4370012033c06280d10302118c23fc69f0d3a364c6ee90d706ce438454a8dd50b76371423590848303002406880cf018610dc352869f0d4211fc23387e90f0a428c044836701820af46a8818113f2278c1cd8efb06ba23b409c80f71b2e0554651418188fe119c3f4800901a2033c3c28367086e030c851808901820af46a880a3014a060223fc00901a2031406780c31b2631fc15b8089002f11c4060400988fe005c21b86a50d3e1a8434e8feb00123cec7da900706ce2a5454c85f31bd63bac1cf8d290a1f0e3c52c400988fe114c85d8009002e10dc352869f0cba194435090830a1d377e4fc8bfd9f5e0d02287c50f0d3e10dc7f5836708fe005c35286a11ac62ff44f189f906520e6c671835d11da04e407b8ddf02aa32da5fec367086e421c6b1450f9fd60d9c21b869f153211fc2878a91205a005c35286a121222ff44fc5091886e421e05780b10303020c02e83271e961cdc3d4871f03013fbe13e894a80133fac23f84530012005c21b869f0cba194434e903306ce35745b58dc508b6433c7f783290682278a841ceeb1f5e0e7c1a089f99f8e27e27f5c47f002e10dc352869f0cba19443508feb1e763ed48038de508ba420c046887920be3bac1cf8f8720df3ebc1a09063871e27e282fc69f0d3a417a6f2c6a50d3e197432886a11b0a37ac04688791dd60e7c6948de5071e055c4fc88f720bb0d3c19c500788fe002434f869d1bba11745b58dc49f6b3ed46d04feb88fe005c6e190290832116c85c8d7e9b87114c85747859b2635bc15d909e88ff11fc21b808300ba06ac15180b30dee) (ReplayFast.packedGroup 6 0x214c1a08009056e1e14416817b19f230c46778cc119f6038c1948471018220bc445482d8f0a0adc32e865110a60d0434f86a1106a11c447690c30a62154c34f869d06ce20b4431885110b6211c1bf841f214e210a476c2b70cba19441a0883b01c6030434f869d06ce20b4428885b108e423420f83291ab121e620f89dc90771974328834100121a7c61e8c2f0a322fd241ac2b70cba19441a080090d3e1a7461f8d751a9a333c071832908e2030441d8835105f107c41748538d4221e4429907711ee23b40718faf191e058454c81d71fd2152a647c87910a641dc47b8faf20ee323c64d905b20bd326e1b3869f0d3a41c2647cfaf01c6422c7f489079bd61a844834a9f80560f6254cc16101c619743288395067204e40118a6b85ba03024c0c2df0181241e2a889071bb923b605c885310f223dc4c088ed07c63f3a4c0c87910a63ebc23189811b9637441b386b5153d26063508551130213bc82c498189e243ac483c69f06ce4384548853f1a5123de004869f0d3a313462e83670b762a547d7851890a721e4004869d056e214c07384710c2e03047d7801b120e23dc618490781ce058447683e700fd23de004869f0a324112476c1610cba194409f824d0671223638c84f121d1214e3c282b700121a84429817b19f230c467d8ceb01c611c40608faf1116154467f841f0a7e2232429c785056e21e43f48f950d3a11c430b8faf0b16214c6b18dcb1a46375403081df08aa03547a748538f0a1a847d78551056e0024476851909e2038c1b38dc51a36214c06048ed8f0a1a847d7855106ce1e1415b80090d3e214454880c101c6315429d8c509123002461a80d518a1148e37d87cf0f4a148c7d78d7e8a47002461f81611aea361422e8cf10d3e1ad4278851f0a46247c2678d7c90f3002461f824d1ae51fa61548d968fbb30c41268cf48fb3098c00981df030635642788d628e0f1fe430746c988e640ca16dc7cf0e0d02a630f848280131a7434f8b6b001205ec05487e91472360c7a48fbd01521fa451c8d830d3e022c0c380f905b61f747a4800902f610dc81b805d00c61a9435088790fb2336c6568d75006a051c04286c90166114c85e8f3b0be637146e58eeb073e3e1c1c7816f11f521e605487e91472360c34f808b030e03e416d87dd1e9200240bd8437206e017403186a50d42021c32d88790166116c22e842108aa32fc6f58ddd028e3bac1cf8d2902de0e3c47b4879801205ec51c865b00ba1bd43f986dd112216ec43c8c9e91231bd43f986dd00ba21e465f47e981520b6c004869f0d421a8c83088ed01163d240c380f90fd206bc0d2818119a633a466d8cc508de14c4775818b038e18e466e8c6319c2187c2208981120d1fa616d80a920c223b434f808b030e03e43ee8f491eae02a483082db11da3d2432e8651068200240bd889104b61fa47da845b08ba108422a8de51bb91fa63b280870d3e022c0c380f901de1f747a4805d01661bd437c87f30fc61b743868f9b14d62a6481e8ccb0fd2326a54cc08700ba02cc37c87e30e661bd43f9874d0dd209e4004817b05a23d1c2f38fc71e9e089c20f800703b60ca404b8cc70516318a535c05d19a6328c5358d5091231a7c045818701f203bc7a48fd3112123b60048d051b0633cc67c8cef010e11744768a2b835e06044d0cfaf198123b6067808d001205ec02e869d01661bd437c86fb0fe61f8c3e786dd0e661e944768cc1065220e411185e703b228aa476c0cf00123ebc67f86b511da03dc6478ff902aa33f2476c08d00120174476904900ca33b4018803903ce00bc1d58cf691db00247d78cff00ba050c09c813b064e12dc111852119fa001c26c80688e130e3c0dd465b9eb233a221bcd8f1ade16ec6d040a988e242ec23882db00121a7c4d0808b1e92061c07c8a99057610dc05481af036606940c08cd3191a333c662803503163bac6708c63219e260413e8409132510de16d84711342022c7a487dd0d3e061c07c8a99057603bc859805d0cb614d425b88ed1a9a332c64d8d59010a051c09587090e1e1fcc3e786dd0df610dc05948ed88e21a7c32d853105b62684045818700561a84351869d11da18341f88cb1892218f2476c4710d3e196c29a84b705b626840458f490fba061c07c8a99057603bc859805d0b1623b47e2808503be1cdc86687a90dca1c4421b8cdb065204c221bc65d0ca20d0416d800902f61a9434f86a108aa108421b89f91dd60e7a32dc2db08e226840458f490fba1a7c0c380f915320aec859805d0cb6353481e8ccb1936358c0428147205a3e2a32dc2db08e226840458f490fba1a7c0c380f915320aec01590b311da196c6718cb08cb7194432d905699c7077c042805d0b1643347e2845b0e6e338c65b87a90652051c7d44a998d421a8c34e8613018218f43528f9891db327c4768cce934342cc004869f19e633e467780cf134214d42628cc119fa06bc85b49a1801242bc67881df02f6021c67980cf00ba1a7c34e818119fe3eac86689a10c1a18647a2825f09d22a627ccc0e901be067a7abcd591963336c65688ed8652051c7b547dd819a033c7dd90a288ff0aa41518d6e886f23b46ae8cdd1962051c7fc42db88fe1a7c34e843705b628e415a87dd1faa360a16dc69f0d3a2dac23f9061086e00240bd805d0d3e19743288f9901163d240c387dd0682)) (q (ReplayFast.packedGroup 6 0x1da604188788e3b03a434f8eeb05da42cc0d58083001230f441d851918ae01840ef8a2f111a058c3fa87310ed21c747fa89f88e3b02241b381ab01060e3482983270272007407781830e3a1f3c3a08fc304c520461b382ed216606ac04186a50d3e1a8c34e829715da28d413e80c9129620444a684f10842358c05981df1d852bb6004869f0a323fbc613485186ce03a434f8eeb00121a943518c431b3213c4517885104960a4c699894b04fe3d6c63a471981d21a7c77590b30356002435286a3187e35bc6a68d7f00c2116c2788a2f0e3202240238fbe8e33002461f808318e2032405986f50dee1fcc3fa86e90e320324041817f049600147fd80928e770bb4352869f0d421a741cf873b1a9a35446858a5586ce295239dc6a10d4a0bb41cf87dd08ce42cc041869f0d4601843ec8535096e2bb41b381df17ea320c57d8af90e76323c54c82c71a2a098c39f87e30e66088c64dc37f129e092c149473b8cba194434e84210e75323e8568faf1989320e004869f0d3a30d452ac38f14c2295452c4bf585da1f7435288ed01be022400486a31886011c7df8d8895331a7454c473b94c23ebc1a0873a95db1a7c23385310a6e1a84352839f21661a746b78d0d071e034c57d8aed15312bee32e86511bbd2bb60d580830cba19440df87270f9e1bec059842117fa2bb257cc69d071e2a665308a55883e2952429c6fb01651f6603086a10d4a0bb41cf90b30356020c34e850f11da214c1b38a99145613c4691838f01a6298421080b30dee1fd438c873d0fb209ec6a0824b1b5d28ae02386a10d4a0e7c324869f0cba196432886a3145e27e452c8341071e0594773824b0b0e34646838a2b1a4d2a6602386490d3e197432c86510d4636642788a2f13f20d040b28ee7049636342c38d331b3a28ae2bb8a9290a7011c04880e50d421a941cf84750cba19446b78d0d1f82418c517834102ca3d82287c0090d3e30fc6218c350a320d9c28747dd85da1a9435187dd145635341b3885315320284149824b1aa92a666a88d4d1aba1a94351829718da110413e8946948329046b14853945635341b382ed1aa21a9434f86a1073e342c1c78a5909e2214c6b14a2b85da1f7485981ab01061a943518061145629ec57c8a9906ce077c050827905262bec131824b0e861ea437e8da916c3115480740a1808e022407080a095f71a9435182930496362254cd0b31ade35e406b8a9895f311cc34f8535096e14c429b850721661a94351869d052e2be41b38afb1b2631fc13e894d1296107c4a34afb88aa2bec63a80d7215a3fb46314afb88aa0d9c07080610356020c0658441016642b44a386f504fa09fc3f98cd31a661e2c0b0804b09020fe403f4af9a16635bc6388d7901922a6622a90b094f7018485981ab12ca29ec1b38a411baa115454c4a4192ca011c04480e10d4a1a8c5204a998106366406b80b30dee1fd443cc719032621e465b4a7b808e022407086a50d4635fc520c4f1141b3efc51749658d4a1a7c351829712ca0d9c51a8a0d1b26375413e84f1129528d635286a3052e1a7c63a8c8309e2252c7fd824b145f1a9432e86510d420ce41cd89f8941b1a7c220894714ee09f42788d9892cb1a9435182970d3e19743288d6f18e235fc6bc84f10882259453b8b611ff60e141258339141928ae17687dd21661a9434f86a1073e23b442989f180c206ac041890706ce077c4f886f70fea1cf41318a0f84f2278a4f8c9f11b2634746ea80d31e3127c622a80b301ae035468849e3808e277606c8f90920f1a842a8869f1ade34346bf8d79071e13c429f8ade91db1a940cd47dda16606ac0418009187a314461f8c4300c2035c22a836703be02cc37b87f50e321cf4131827d184e1f740c98c2b10f303cc0be47dd86ce1a7c35087dd10a711cc82a48438d421a8c3198ddd191237bc2208b66906b16ec76f482f80121a7c61e8c2f18ba146462b8329105d20b627890e1120d1f76350855100121a7c28c8c5718a230d429f8a908e1f1a7c34e89eb10f2278a176c2ed00121f72176c08305da1c3c34e808d056609cc13c8afb146a096c32e86510d421a8c0d590c3111620b442983411f6618cc41a8dcf1ab237446e2905f0c36163435a8c18906b1a843518633108623b442d883506522fac6ae861b1acd216e42d8a470be2179c52748ed9ad60ca434f8ddd14f6422c2208a0c905b00244168c4c911703ac7af48538e1e023434e82b304ee00a457d86a50cba1944429482d8012317422e8c3d00c220b242dc69f0d3a28a4520841f141d214e1268339027205740ce484781d6438a176c70f08e21a7415982ed0c25210e34f908d19ba318c2208a7716c20e14506482d801230f46288c39184e0ab401e8441019620a657c80968e1f1c3c0d58a2a8e1f3e54429882d20ee1c3c32e865106821fa434f869d06ce20a46ac8cdb1ba201840ef80f5065227c44f586b50be2372c114846f0a6a1cdc25b87a90e2204c2414c3670cba19441a0869f0d3a20a42778a950cb616ec1948d6a906b13c484683291ac520a61b3869f0d3a20a44f189eb09e2196c2dd80f51bd611bc29a84b721aa04c2387c82d20ee1974328885306821fa4004869f187e35346678d8500c203d4194883508de14d425b81310e1e1f3c39a82491a5e076c11148358d3e35fc840882f8d6a28ba416c65d0ca2) (q (ReplayFast.packedGroup 6 0x1964324824b0d46160c1af834910e2308c6068c19149e168419488ed9f5e339a438c69d10e20e1455784ea90e3290c2f88a4690b3002461e8f9318a201843d3c0b30c3e3d0a3b4c6a10d461a7c7758639036a196432890db0b3a367430d85ef89de2faa291c0090d3a30fc62883670b7623ba21bc38d0d3e3bac0048c5d1b4235ac6ee824b08aa035c6a4843704f636140e688590a61106e05082ed083637446e586b51ba2363c6ac86590ca21a8435185ee8837106c0db80a105da1e9c29187691ac6196432886a10d4618d42ce8de90c3a163458084eb06f630623b4c6590ca21a84351876890a3002461f851921c2315a3d3d0b30356020c004865d0ca231746b58deb01c2018479d84f1145e27e40b6824b064e0d046a481db03ae088c29b87370f521c7c3d3817f0a3a03bc25b813a8837028417686590ca21a84351841b1ab2363c6e88dcb0d6a17be31a859d1b9e18742c68c1888371a8417686a5073606dc05086590ca21a8c20d85ef10a2358c3b4c6350b3a1da2428c5ef0a46196432886a10d460d2431a859d0ed237a430e858d133213aa417c28101923d1a3b4c69f0d3a13c435a8beb17e2179c5f645ef8a460e3485981ab01060024324869f0cb2194435086a318ba35ac6f5816d0496018479d84f10bde322402383490c6a16742c18def10220ca43b48ce8902328a4516859f144d1da60048c5d01c201fc046869d027200a413a82791e7e104c6ee45ef9a92032414084368a4736846cc84f10d6a36846a8869f0cb219447db901088371a8417686a5073606dc05080090bde21442918c3d1a9a358c520881108364382291c2ed014206dc2f7885108ba0afc32e86510a46022406d8769068220bc7af8a7a8ed306dc22e852301b6022405082ed057e1a7c34e80c10ed223dc1b385bb14f6106c54a4769801230fc2318a7a8a47018417681b70bde028485981ab01061da44088c710192148c059485180121a9434f86a318ba36146048deb049613c41498d490fb309ec4a545ef8012310c6a88d6f10a229ea21bcd6b00c23d1a131c69d086e292476f41b78d421a94176839f014242cc0d580830d3e06dc6ac8d8f1ba2346c030838f01a6098c3ec8dcb10e214c479e87270f9e1bec3a980b30bde400a438c45310e11f6668d81ab01063cec05986f50fe61c840df853d1b91098e6c78d1b071e00246268dd10d421a941cf86a30d3a0afc6ba871d06ce022406c8a6114ce1cec06085e908ca18e453141b78d421a94176839f0142098c3ec81b70cba19447d7834109de27e2446c05f1f5e332a438c061011a1a7405f827304f23d1a42cc061011a1a7405f90bf04e609e479f41b78d421a94176839f01421a7c42c88ed071e22346b590151ac613c443881b691db1a8434f86a31a52348c27886b50c6a4064693488d8d421a941cf869f0d3a0e3c44684ef15c62b9c2f48f9d15c922360698061216606ac0418deb1e7613c40598a2f20c61be419387e30e66092c11181db1a912166004869f18ba30d428c8c57071e1ad457347d98d421a941cf90b30356002434f8c431aa234447da8da100c206dc6cc87d908de14d425b88591f5e334c77d80f51ede04c242cc08d0d3a07640ed8275051634ca416c06104491f6634f8c75018e143c05f8535096e42b47d78cd28a1f023435286a30d3a3df413941b7a16606ac041869f0cba194427886b5145e27e4573834102ca247c0dc81b70a3e02cc42c87a484c71a8435282ed073e028415f883b04c6143c476808901b211bc06047198c4237ba287c0090d3a317461f8c350b760d9c869426385da028435086a5073e20ec131850f11da0d9c41687d90e3120b6476850f216627c44168d6290771a7c34e843714922bf2050c2ed0d4a1a8c34e80a1011a0aec139827703ce0a6c41d80db002d20ee05082bb0d3a0234139827905da42cc0d58083107635646c78d1b00c20e3c0698dc31e8d20ee17680a10d461a9434e808d057609cc13b81e7053609e485981ab010600246e1883b08e6030406c888d188520ee35086a5073e42cc0d580831076223406c8016911b002461e8c35200a01841c78f469077002434f86a1188634446cc80d909e2030423385511b2614fc56f8a9106f62f923b4c2ed0ed2204441d885112c91da635286a3052e1974328834100121a7c61f8d6f1a9a35fc66784f1065228bc49c824b1ff51c666b184f11455098e35086a505da0e7c6a687d9120d028617690b30356020c00486a50d461c646268d591aea01840ef83670ed2098c05082930496369243cc16d1b491f760708f6088ef035c22b80b284c735d46c78009189a1a9434f86a3052e31f413e80c91296098c4a7873d0fea1bdc05985171b963bac6e2894708ee112c4a284111b711da66ba83671ab201840048c4d1b1e179485981ab0d4a1a7c350839f1a360e3c0698a670e3a0364023873b0a0e11cc29885370aa611d42098a5300fe050c0e087250e4e1f8c3e787330ea63f1480186750b4e128a39dc69f14b2299c3508dcb0a16153c52d471d9aea363c35286a320d11c6617686a50d3e1a8c3ee873b1dd603a438c88511022022438e8047141a106e023885106ce1a7c77590b30356020c35286a309e2358c03087690fea1bdc398841b016621e444682c71b5e326c7a5488d86ce2a6243cc0e90d4a1a841cd816d1ec1) (ReplayFast.packedGroup 6 0x216c6db4519872a093428c46fd8d3a25f237cc08b0d930adc00b44eb89d6335a34ac009188d14664fc8009187a313461783290a31148e29189f8890b36944fc865b083e12141948d4d0b7635aa1c3c0a1070e093435286a1073a02847a4865d0ca20d046d289f91e9205e4291817a8bdf1a743834523883e335c27584848a33107c24244eb86523552242c70f13e911de02f806119950e1e0bc817b1e92022c004869d187a313461a8c2f055a0694194838718ba16ec61f82b311c209da1c3c08700c2002434e82b70f0a3144448845501661be43f18733070e08a40ec81df04ee30fa1c3c2b70d3a162c131c4710c2d028600480a104c630c41228cf484c7098c0508a390d4a197432886a10d460e1c23b8485048a08fc1cd82931b4a13ac28c8faf067617ba28cc2bd206913ae1b3869f1b1236bc278894b04f634da242c47706ce0e1c13180a11472002424284eb0a3208f462345198012310c352869f0d4630e414987d88a1f0cc409c44eb8012146478086c8890b00246218c4d0d3e1a843518c5d10a23bac31c852288ef028451c8009187e09146b943878142090c1c34437805a0f621c3c0090482311a131c6a10d4a0e1c1cf80a114720024351869d04c631346c78d1b1aea1c741c7836714ce298439d84371ba217a431a8a62886f011c51c86a50d4611cc81984eb047e0a4a131c6a10d4a0e1c1cf80a10d4611dc21b826301ca104c23186350939098e21b80a1070e1a84352839f08ee28e43518fcd047e0a4c24289dd04c5121622a845d1bb9098e0508a39070e1a84352839f086e143c1b3869f0d3a098c4278857083e2112131c6a5014228e41c386a1073e11dc11f8649048a194434a84370a1e0d9c0d5847f1f2a1bf4242823304c620d438c8da88dfb196432486a30b06210c24285bb156517be41a8db68a1f1a8435186390d3e35bc6c28d0d1af20e3c30f84ef15c91216242850f1a220324633450f81a6031c63a44eb81ca3e42242c0b30dea1fcc37484851a6631d401e827f012512167fd8f4488ef28e4004869f0d3a30fc6218a5518690e1e0508009070e10dc05082431472002434f869d18ba30fc2dd836715f910de0c080a0870f090c62642ed9eee09a20c0c4712175028634f86a10d460bb40508cf919e642cc043848503023bac67d845501ae10dc68286390c3e33d46828cef00c2002461886590ca2092c676859d1a06076c2c68c191e9e0e1c275443799e61a7c7758cfb19de018404390b3086e11dc5b081af134111de34f8eeb19f6035c22a800918621bd43f9878b0a1d10de34f84731f71060624280a119f2021c1768cff0302341435a843719ea341467980091862192432c86a10d4605b412582c719da18d4681858319ee18742bb8c0c886f341435a8cf919e605ec35086a30c7233ec820861f083e2dd20c0c43708ee33d46778cf308ce33fc7d58181001230c485986490cb21a8c0b6824b058e33b4681858319ee15dc2f786fd0192319402387dc8dfb076c030869d1e9e3d142c5827b0dfa185a2f7ccf308ce1a94351869d0c3217bc30982cd05960aec149895488ef33bc6798cff1f5606040048c3101c2018485986a50d420e341cd816d049633b44178fe118c910de67f8fab030233bc03090b319e600246188cfb01ae11dc37a87f30f1610dc287ccf502da340c310850e8dfb0aec6784437830233cc0308cff08ee1bd43f9874d01ae0e3421b82d4890b0284677806119f2021c17690b319e605ec35286a10d3a0e7c67581a5071e034c24286fd20ee3414046845d01661bd43f9874d1e8e400c13c85e7218a09d237eccef02f6197432886fd084241ba37ec0d3034a021c37e8619086e17bc67d46fd81a606940309064890b0bb405086a10d4a0e7c67790b319e633ac0698cf9010e06940308cff1f5602cc37a87f30f161d341c78485200618642f78d050c3a340a2f7c0610d3a119c309860d0576162c833448599fe33ac0698cf902f61a7c3508cfb0aa214fc56f841f090a10de3108d028837007c03f42c7809a3b9a0dbc2bb0c2d028604182ed00121a7c0d590b3014206dc20d8eeb058e31346ac8d8f1ba23714030845901ae187c05986f50fe61d343c5843710f2143e07081d71f9a14dc37e4437a04e363a163c2ed058e13bc51742c785da02840db841b0d3e3bac21b87550ed2117435086a30c7242cc0d58083001220ec1638c3d1fe23574070816d0c3e075c7e6853700fe0fe424387950ee21bfc5b0885d06f62332163c2ed216602840db869f08363bac35086a30c7210dc3aa845d0bde1da441d86a50c92197432c865110b205b4125859d1bb21a4c163819306462ff41b142c780c202340d580830d4a1a7c351869d0a1e0a6c05f82751f5a14d40ec82c7096e3d3c856858d11d9216634f8eeb001219743288c510c3e3ebc1a08c2f065227b41bd8a4e90771964328859d1bb22c02387c70f06f628422f7c2ed014206dc20d84370bde20ea41ac69d06ce20d22f7c69f1dd61a8435186390eaa1964328859d1bb217ba3aad0b30356020c6d08d6b1bba018422a80d701661bd43f9878b1b6e035c0048c5d01c205b40eb8def1f9a14dc31086fd80fe0fe424344378d421a8c34f8eeb0c7242cc0d580830d4a1964328838d073610dc22e876910b216746ec88711fe2357416a87550f521bf44468b6090e3))))) (q (q (q (ReplayFast.packedGroup 6 0xa4614a86b105211f4e14f8ffd04c91f4606d8f908f9f0eac1eb42d3810a09ec0ee82d28f97429403447c987620ebc33247c38c3e1164241472d8e5a1cfa3e0c0e909351efe19f813a8f7b0c6c3ddc05502451ede06482a1007a076c14082230e623fdc049433f8d0e0ce219bc3370cae0cfa1ccc1b3073102ce03080b280db017403642d3853e0b4a3d9c0811f4d1ec60308f4e8f57018441c47a98092048a0c0c06103011e9604289888f3f0344804479988ae3f923cbc2a3200510a604384288f2b117c87347898102264a3c2c1a320f11e0e0d190468f030204854477b854e3f9a034c05d00d1019602e806480d70174035406780ba019a0bec08302f9088e0308222812f020404b4265810a09920bfc08302fd060e0418182812702040494427810e109a114c0610451089e03082268263017c098412b80be04aa096c05f025904be02f812e8253017c0944425810e109204ac08101290266040809884d30214134447f8cce11fa3bbc1630a1d1dd63f587b08ee31fdc3c447478fee1d1a366c7e30d991dbe3f187bc8e5b1f8c39647058fc61c123b4c7f320d91b1e3f986c68ec31fcc3e547558fe61e0a3a5c7770ee91d0e3bb87608e7b1f6c3e4473b8fb61eea39bc7db0f6519163fd86448e671fec3e1472f8ff61eda255c77109551cae3b887d28e4f1dc43e0471d8ee21eaa38cc7710f291c5e3b887808e1f1ea43e8470d8f521efa36ac7cf0da91c1e3e787a48dff1f3c3cf46fd8f9e1c9a365c7f50d951bee3fa877a8df31fd439546458fbe1912255c79909551b563cb84aa80331b5400c46cf8d9e0062366c6cd00311b2e36580188d8f1b1c00c4523819a017429146f780c2206237ac0f500be3e0a378c08d0fa91a6e333869a8dd7199c78146d18cce3c1234cc0e91dfd10ce04784328b0719a42c143218cd60c82191c66b064510d604784348873023c21c45cf8d3a173a13bc08d04ed09be046826e84e302341384273811a09ca34bc08d1db509d6046827489f71a7c27d45d38d3a174a27ec69f09f913fe34f84fe89f31a7c27c45818cd216022c4c6690b11161633485848b0f19a42c345d18d3a17422eac69d0ba9173634e85cc863f19ac18f43258cd60c9218ec66b06391a4e33386988cb7199c34b46518cfa3c9a324c3b31e1d00260048c5485a70b4c13245ef82c604e2291c9d300c914660ad8f7080db1514204806c8a2f15c40174513850a1d7c3ed874a89d70db4149447f8cfe1a4a211c2a3084511de0b281388847034c1c782ce883f3e8c39e43a1810606ac1b380f5055a077c13487430f521c7c0be43998732404c09885170e2208941c543998a2a144c7bc838a870f14c429984ad09fd08963d4876e83030ab40d583671e960e2c39987e30ed505ee1d086ab073102863f987168137026c0508da481673d2c12f8f1a8143060405081890316021c0bc865d0ca23d2404d833b02f61a841c386a5073617bc4fc8421083e02cc51c847f19ae017c0d78225047e3fec69b8ca718f201040648828844b0e1c04d8d88830302841c3809b0d2a021c0bc865d0ca23d2419d817b0d421a941cd89f9084202cc51c823f08fe060423f8d891a2a06bc02f80d3071e3e3c7a34181810e3d246628cd30cb60e3c0c040b3814205e432e86511e92026c19d817b0d420e1c352839b0a45026e1c380a11e92002404d8c4d1b1e336c122824b2166017c6ac8d3b0652076c11187370f521bc4059818b18fa061e04080c9050200f404940b381420e1c04d8009189a09146ac824b1a76076c8598f4919b6017c19482230e5e1fcc3a6865d0ca20d046c7817902f61a94350839f1a36034c1c789d9059e097c13c87651ae9026e0bc817b1e921a94324865d0ca21a8c0438519048a092c1a084770166062c0b6829b03121d9419187e9030e026c7fd8225071a0734043869f035e108c7a3845308b610842988d63065224e2211c6590c921a8c2c180d7019231b463f8c8718d60ca4163893b0aee31ea112c6490ca21a84349836281371fa435186a5053611dc32e86510682021c34f8d51194631d46998d6f1df6010413f81db044624e439b841f0f521bc404d418788ee332c6698ce7198e318c6468ffb03b6032401d80930dda1bac3f187f50e5a1ccc3a78201044a167c16840b38d421a941cf8f490cba19441a0808702f205ec4fc842108463d2423b90b30cb6022c34f818701de03e40598d0b1a0e324c19481db0082088c00c86d10e6d02ce34f808b030e03e40d790b31e9211dc27580d3071e02cc7a386f504f21fcc3b287210376051464b827b193d13ae23b8d51194634cc77d81db1ede13aa32dcf49198a334c66381a501a60e3c7a3827904f61d9466745198012310c2f782a30a3117be043818903163d24004869f188630bc80f8c2718560a8c02f81af007617bc04986eb0fea1bdc5b080b318a2116c7758c568bdf002413c827d0eca30fa0c0ca390d3a21dc0c0865a8a333d240048c43200a30bc61a81af071e40ac61580f1028a00247a48c2f00be021c34f81bb0e4a1c9c3f187cf0e1a1bec09580b3096e114c22d853518ad13ae078814502510e1e00483870482090c62344858116211a1c3c0a11e9219743288341070e022c34f818700521bf4073817902f63d2428c84eb0df21212275cf4902f205ec28c84eb05ba0bc42f787f91b4a) (ReplayFast.packedGroup 6 0x60a6d7c1b3056241fa464c29f119136a60d480f50261369625783bb0cc9056e0ad813a9b4313dc5b7463b854e08a231bc6370d5218ea6cec103098205026ccc1af02611dee04385bb03be1ec4416877b0e720b2c39585f69a7734ec2fb4d979da6152a6c9c46d0b8e0eec21a4d8f971a140c5aa4d8d82f2106427e48df8276008c06048dd91be168446e4d898fce1ebc2bc4d8589aa049c7198e5d0882396a6c1c6870cc935fe3618f168fb71f6c20b4d7d8d020d4432d4d798aae15e26bac687099135ce1a38c789adf0f0c2d785789ad719b4345497d8d62066c4be81989acf158c2c04d638b06160402c8c5c9abb179c2ad85bc9ab30f341e7802e953f007454f48ed811e02344764d2985821892691ce791d0216ec7454c578cfa342a3dacc570f6927e610682909183083419244a5894a213233dc9f900d1129669784a50cf622c245ec36b063919ee44f867b1a32140444c467b8cf6225a407c47b0c4519ee40785070cf622e6047808b09f9203e419836f096e34a435e8d11017a14cc1ce81c5011a022c731838506ce203c0938e568cf719ec45c850d117919ee284851511811296252867a900f01f40ba467b9a5e227a252c833011e022c6918501100e22647708d1909fa13fc3f288970a0e12943cd867a9a4702240458d229aa3174c2ea85d70c2935362ff86349a930224045819c9a5f0dbc044808b1a5d350622e85fb1a771c3c12e4d378fce1d6c4944d338aae15ea697c1cd033534a61b780890046006c045835d06a6048c0ce4d278dae188a618c66b18613466047808b1a2b12b427f498b8066019c4c587809a23213401181390112022c68a8d190d563442691c36f038a066a68ccd1906de34760e2839c9a2334440cd4d1b8112022c0e3819a9a3320cc1bb886c9a2b0224045816302be065a688c5190339343633f8d0b8d7a196a0facf69025107ce0f981f50cc9341e042829f04b934161ba8ff29a0703ac24f4cff98ca10ea67ec08708b61da267dc2ad03663f2267cc53b0a4133de06e82891f2133d623883f499e7118c24e4cf185660a1c677c1e704dd33b6025807e99d716bc2d58b38966316942d485a1166133a676b868c99cf0f7c0174ce3888210f47124ae595ca16fa670c62519bb1b5c3f64cdb9c56053c70a4cd788661752669c0e901b638a2667c61f199716ec5204cc78066110404a4cc589e21092464c27d012623244c34cc18b3208e265fd073090532de0218112995b16ec2fc470388061c0c0334ca381e203d470b47038e06044a64fc1051e41326e02f90dc992f01640174c938cfe323e35d8f1e991b15b4644c6850cc9321e05c80b70c25107e14f82cf083e261a641c29f03ba09ec1324c7f9f4a0b4263ec61f05a931ee07f81408f8f11a43e34c7986060dcc18f428f851e31d606e8f9098e315542bd4c6d86be1b42635c11d063d319e106831c98cb12b427d4c638bae1aca3e3c3b307e11dd63ba87c687b7177431e43d187a200841ed4c5d875a0f4a62bc7430621315626b868e98a30af430b4c4d8d820bc431a4c4786d608541924c438d86152a61fc6bf0d6530f603e817698731afc2488552986b197c2c1858100b20ebc1e94c3186d61aca617c303064130ae1b5831e984f071c2a64c098bd217025fec5650b992fd60e6839c97e31a1c09a84c897d71ac4355863297cb01f420b4b758d820bc41d14b618ad2159c0174b018aa22bf60e580c095f715942c14af985fa0da2576c1e704e12b9e043808515612b9613387c695c70b8c1cd4adf88ca2ace24b80c09563155c2e14aaf810e11743b44a998112036c0604a7b81d2438a531c2a3071e0e22530c039019e10140344a5b8ad6173252cc0c9088a00fc04b452b8a5612b427c48cd812623340de4523871e06942914a5582760d3c0a04a4f835e0ca40944a49895a149427c4871875613144384a47819600fc2258096911b17644464a4184f607743e94a3980a63e4251ac08300c20ab40d58f54945f241c12a4a2d806e01a228bc5730a2d165e2c985970cc928ae07b84c5027528a61db83b50cc9284604282a9156128361b9831c85db0214154836705d927e67b3882c93eb0ca407886f71eda04a24f8c053072f1f241e94393872e0e4c35949ed88c60fc24eec28f1f212766786854a93a70c9c09c436586ca09a24d0c1db20923d9c111499986060c724c9c46f07ed262622b876892fb013c7c849658a92075a4aac03307fe112c4a6c0671297262c04a49478dce1c64243493b8aca160249ccf530ded247e318862f0d6523de1b382a90142407447b801304d1241e06e8051051a3e4247bc367035605f2477c3750bbe0a62396c1dd04ca1cb41004845908a1852476c56b0ba5180630080c091c303dc0a048cd9fee1c8a448c46f098a0fd2446c5650ba521e638286ec90ef3db4113487188de0fba42ec0a102fd216e382811290b3112c04a485788c60fba428c5450379213e231849a908b184c2c985d290871fac416483b87560f4a1eac02d07a920e637188358dfa06f2417c40d209520a63b48f7490331da485047fb8052087a3fcc119040a00ba3fbc12b1dee05fa3fac3ab07ed1fce273817e8fd712dc2c583f68fd33d9c37b47e38dc201a23efc4711dd91f0e06784090f851f76335866706c51f6e23183f68fb3176c14947d58aaa3b6214ac03b0125)) (q (ReplayFast.packedGroup 6 0x1aca851c1990336013c09144d989b22c72635c35918d542861aa8c6aa13f08542c25099895e199284bc5e920794256090821d0645424e3e88053033942466ac858086a30d44349508d85921892845c3cf0b09422628289a8a10f2e6c842c50516ad420e2358434a10314145a44b538a0a2d4a83fc5e9059240f2829c1e720a541e62b18584a0ef177472b50718bba1622837c35d02ed41b60dc83908fa306643e8819c9e1f04d478750698bd2188a833c01f005a0f4a832c04d04a5322633485631911418e58285051625418610b858895cb2b94346505f973a135c58f5059959a135c55c4fbb88d614ca265d0591f76132a82dc1c5033231ec0b8505996f22e6c2688b1289972e0c2658b1ca0af19b4339866f148941562b482070b0d26b62ad85e70b7d26ae4d589ac9da317a476849ab8a0a14044d54f5d81ba28e247fc4db099a135c47f491b816a075c7ae49019202135426e8b2292032404268891aa0a70acc1385051842e16127b2c1131eca06f2823c3ad086941162f48deea08307241cf503f8d0a08cc2b1859c9a4f1fb423d85b11a4d40f6670841ca07717b42d28622a06f167481ac47107dd25e64bc850312cd37ae0fe85ab179719b45e54bdf875a10e25e5c41d16c73b643f386431bd51ed632087b496bf2d8c282850116bd2d8e5ef850316c52ef62858bbc96bb14142808b5c938314542858bca935b26b428189c0a06714545e2502d9dae1a2a815c569040e160a814c5dd1acd3d663428f5896db2fdc2828b6ca04f28542808a16a0472b2c810c50315892e2e5c5850316a12e465c8850316b12e265c48503169d33a66748d78a03f140c5ab4b4b9696140c2808b4c970f2d442828b9496972d2c2828b86936326c428189a89ea33fe47a885f10cea1ada80cc4910c6d405628686b6a0231fb439d858ea01f1554337903aa0130bcc31e50078ab617c42c7500585e20e6a54eca9d0c793486690863ca0071a1419e4fe583fa3b267f28ec88d731ae46be498185e626027f5c66f1fd53ff61788cb09ff70bec1884ff98ab617c42de4ff5892218ca7f8c2e705253fbe1738fe695bb19c456e4fed88c210d27f5c5a10d193fa61d9846908693f9e10882929fcb0bec7ed4b3f86da2cfa7f0c2e70c6d2ef62868bbc9fb30d2419b4fd3805600840914fcf895e00ba3b9c7730d1d3f36173829a9f8f19cc3464f2d84423cb420e43bb87760eb42c04fad9f821ffe7d687fe9f8b16c43454fc38b5618927e0c6750bda1ada7dfcbb10bda2ea259cc5e90be22ce27dec5e90be22eaa7ddc4cd09ae2c3a7dcc4b10cc92f1e28a8bc69033035c40c4fb78d7e1542470c8e102e93ed62d58ed89f670ba414d41f195f207c44944faf8bce2eba552c37b15492cfe171829a96672ccc59f4e639cc63b227d6c26708393eae10885889f4f08442c14fa580fa05ba7d1c1ed057209da7cec4cd12113e6e20882529f2b0aec3094dd98b3e37626e2c0d11b8905f6151817c8d9b020436648cd818e23323fcc2130ff128460d58a1085db06ac176406d81a201b23d9c0c90f6536262d08d889e37034c78d4efb8cea3bea3c3c3a70f0d31f606b8c7c99f7018467d4f93819a40fa7c7c4650a6533e622b8cf893eb06bc4fa4db7835a36da675c5a119d52166065885899631afc6584955819625523ccc0d50f311e5e069879688531174214479583661e523c4c0330f113d3e22a8f4e98d70dcc6354f1780763c5a7c3c59f18e1330615e8cc0988f0d4c62349dd81be27723c0c0c50f012ff62ec8bfc9ae704746b9469785721a5a028c051043d3e0e041808515f13df6354854a9ef311cc7bbc2bb01813dd62b285d90b053dbe3148cdd0d21238609f88e102ed301613d8422967711b415d85cb0c2118ee0ef863a8cf319e433886771835169e2d685a70b62301259bcb33167a179c5a04b338bda17a459b4b318b3e16b42d58b3a965f2ccc5988b2e89eb041c27a4f619eda04ba7adc1db055a088a7acc6650f923d5e2b7802e9da319b476886b69eab0eac42b4f4f874e10f421246f183da1bc27a5c04507fa15dc1e34f4988d613dc2984edf86ea1afc76f460f83ca08e2306c60d017e183a551c62115453d0e37c8730899f133c26a8b9a9b1319bc2aa8d890d193cfe27d843a8db71b6c35b4f3d930e35146834f3b896e1e12793c49d1a0a30fa78dc281012506560ca86b29e3306bc7244f17818e0252787c68706813c36382871a90f300ec06388789e0b0ca43c14f038dba0192780c45b0f613bfe0ed82229df717b42c74ef78ce21a3a41cc0cd0296068c41c80649ddb077c3d84ee7854e3f623a7c6f90e9d3b7e2ef86b29db705340d181c09d8720e48244e638fce1d6c38a4e5d89ee1c7a72dc6c11db9395e2b185829c930ab485a4e33829639226f7c66d0d6d372e0ed8dca9bd71d6c1884879812a21e40894de98bae10d26f2c5dd0b01377e1e386fb0dbd37762f086b29bb31ed46384dd5a0a20b426e8c2291eda04c26e7c36f03ad298e0d28a629b970a843d84dc983b60abc4164dc589021f8e3f1878e9b87011c06c807e8f0f115421e8425078a1df43c34db99e220fc2464c47107e11e9605c80b70c2d1c7e1d684328d9b00f415581dd04fe1b3439f826489eb13d4790417d86ce09f438f817d000a004c464471f8e3e3e246a286ef0f4a001c0494db789e2) (q (ReplayFast.packedGroup 6 0xe6602f83989a83021c6a0426180be3e5a059c26101653b0e0668ec2a317068c6fd518987fe00e40334f238e6a1b8c032800710590ba60258f2285b30ba416c80c0a30f012403f4c6786e2319a8c2c2310b39460e2c0902b1ab14606072807d093945fe02b83d2a2fb0c1c18f517b81d240c28bcc2b7151d348669086329c9f43b42928e4ea2ef01f4896c13502e5414618583090ac60f846ac9051223d393e58c84d7172d380e7278e03028e39627d9c09d1f650e5e33485dd072e0dcc10a912d0b060d4c1ac86590cc230fc84a891b225145d6045808f09fd45ce09b8ab5099145c609b833ca2df0cec11e8340a2db447c7dc51698116023c1c388b8a2cf04cc19e516385be181c31b49f185be180c31b43978bba19a41cb837504220b9c2c4858305361964330865313e145063428233206d05f6064817ca27316242c1856707a530d619b823b0b062fae33086530675276611581f6872f17741cb90290b02159c8a085dd072e160432c8669186a2bec82a90612052159c4ec8c3f05be0fcc4f686bf17d6152c29486169f6f3dfc36f49d9969644f489c8b031e2214ca1cbd1630bba0e5c35f863d22d23bba352c36f039a067a242c5070a9d0e5e8b18ef305e628e48b78fb70d4a2f8c16f82f30d7e1774334848522ce160c3308653072e006c4ec4fb785be0bcc7798fb707a6009c8b64fb7838e006c02b81971f6e3c828b7c6bf0bba19a435986591ac6026a4eccafd091e2762242c5530a9e12140cb516d8d7e45ae0e3855315be153a46ac37b11a93ede060848f0a4e3eda8b4c5dd22ce395a8b1d16322cf085c41d51658a5603028b1c5dd186a395c2c1856716961f1c55a84f8a28b4514510515f8ad208242c151058bfe181c13b47bb833e066c07c87ba97c7015c0914ae986163c824e0c9c115d22f8a581cd19227a00ba528ca51160542662b4915a8cf31a1c84c421d8cf24412105c21d04152a461b9819f033604648af418d8a4a29e40c6854e94f314946324a7794ee2a442818a7894ef14042828a76a2c317fc2e7515f811600ba8aec6ab033d456e2ee8582a17f42fc5ce4e33811e38ca8acc6ab0c69455e34f915692670dfc1bd8932a2af447c6c14eb98a0a2b1275aceb50d6a3ae2883c185220d455615982729b0712b46c15153a1d20fba725c2b3056e173a57dce4b15f54546159826ea29f01642c04859807e21628a6c1e704e944de07f81389c9717742b28d63225538ce1d6802e9bf344dc54044398872159c1d6858695f7177457d4df59bf2392c7198df49ca704ac00787689bf703c40954df99bf637e40a88e529bf705140a38dfaa29716ec1324fd19fa2026a8a4c3b90865451e09d833ca28b285c26b8a0484170dcc1054ab588de0fc2528cab506ee2942895c5650bba2ff42e981e72255450e6b983030f7d3a6e1818d828f7f1efc19b4e6b9cd60e3c74d514193da232431b513f8962042289ec4b5030a44e489dd08309fd44e627c84fb086a061478851218c7a448431a420b8416449489c4a038d0a447c33249ef93de280a89cc119063d276e1bd89da92030eac89248ff91fe240289bc4d714d144d656b837b151544ce19e913182061992897d11f06713ee63438fb8a25b160c330831ca257174c301826ea253160c33085670ad20c8c893c119005d44961828307005d447e184911ea24704cc0b7512188ce126a88fc30b005d4476232849aa237185c31b4bc3813630fa532c8fd09b62c4a3bdc2af0ef51b6e33686da940729941c28a0295d314345e144d9922e13645cd4ac7958e141457450fba1f62b5a88cc68709620c2c33251179e42067282fd05f17752fc65f884af07e13cce3438f32a22b2a3449489bea22704d419b5111823a0c9282cc663067127861bd837f13c13a5e82c8ad69cd33a5c1c78e6891e70ddc479510f83b628d2886ca57070a27da4f7c37f06f627ba885c0fb01fa19920e1c1c301813e9e2b285db1f4d442669b841c85db077c1765107896a13ea882c66f17ad1ffe3ff8deea20740743905101838e30e287fc5031209201e0e38135069e201a87ec4d5122943ee56484d511e92dde48584d516ed43e64ad84dd11a1244e58c84dd122543de26e8908a19f008c86750f392d2135446850f196fe135448950ef92d213444ad50ed963213445bf50eb9572134456450e98d061672269cb83122e134c58e4d6f8aae35ba4e6c5a10b562732873c0df1471439635d8d7ca1c3071c2a950dd87560fca86dc5570b79436612b8ced04a1168e2d18c16894f19dc2534b7586a62dd286bc1271cb12f2e0fe8bcaa1ab1a142ce50d3a1820c72868c5e919c235aa867c01b02463522866c98d03fa2752647c67d191d407e80f8b8ea197136c48750c9899a2dea863c50514151ed63da857a9eaf1a0c332856d8ada3d5a25dc07d04a9129e3cd84a70a2a12ec0928340a18b16ac3ff90449e8f0a8c06b8f46a00b1b0480250c3899a25a2860c205042600ba85fc50516b142f61ae8b74a1771d543744f3d853e3cf285cc0d70c3e0a947a250b785e6125431b4ed78d163b5c69950b38a0a2412858c8530e0e1472857c17903311fee02a87fa98af0d7c62b435b86b61a4a836c2c920d90d861b086929783142c2868bc092d714044b550ad8aae16fa7ddcfbb09fd42a60af816303312d3e2828b4ea14f28a41fb50a58bc6) (ReplayFast.packedGroup 6 0x35240604d1182861a9c35682df0c6a0aec15e8d811aca095c4fa816319c927b60a183f9110201f462c803500d61b94369924d039e1864085817702de34941a78d1101820b7c3cb8d9a839f27b480481ce93db1a9c24b923c839f199c0858077099627b48a286af039e3a5c1bf905e839f073c85e49ed869e44b2440cf9913da22046ab9062802f1a9c3568633153a005a6abc6690b5e135c5c948819aae42047cc926d1102101c206840124ee4a02440d0811f3227b493686690d4e1ab458a88810b4249c458b92730a9e49ec56f52778cd2191c32683d11b4649dc2a48163099149de30c810b0d4e153c68b84c502de3364126918b1b1647d43884d579f3227b46ab8a6521023e644f68d5724a249b408586690d5e23f458a815302aa168458b9277033e370c6195277a4e249ce24786a70d5a490493c8afca4e31a9c356854b153a154c31e8529151d355e334927293db49b433486a70cce1ab49289271080e103420092811aae1364247849707a2312403f8dc3004227b493b924124f2030293bc10b24a5355e94092771aad4a063348dbb189e49f602687ce9aaf4944085866724fa01c493f9283250205c466c834f048a28841948d56a50705b46d1528182ca368a93fc6690f9d49f635386ad1892118c77780c124f7181c93cc2df0c6949de334807724eb0f4462452458d5e1a9c35681c70a9e067c06084c513c60b7c0b8863504964912938c667163949b693886690cce49b2938c66924e216bc2d88ba2a4e713742d7890ea4e319a458a85ab163549b65d28bb70b5a2c727ccd0811f320f9c928926724da49be334866722ed49b61f3925124ce199c8ed90869b2f14a46cb526b8d4e49a676985529247169449152678cd2497c8ed9265a4c61684865d0cb1725498e5ca84db122145de5d28bb720df167c5d64f99a1020f9c7cc866720de2eb492f80bb23b62e1a837c10b210245dc7cc866724c62884085807d20de199c56b8377151541be0e2906e95ff308c1bf8afea2ef0d3c8bb52638b4202ec334925f23b649865a78b92a4bf19a492d925d8b4a16ac5cf525b8cd249665d192578b422eaa804c6a70d5a12548044f999f324202928c10b24a93e661f183df02161abc92a80c11f32495403e9251082d49563578d48a4a349440e192538d5e067a928c66900a60f62927c66900360f62840c66721022e0a926c6a70d5a12342388632a4970b7c1178256a493485c0bb816f069e31ea840c66916f616ac2d78b81161e225c8ed908116f1476e35386ad23b5491e8bc8632a48b0aec1495243892a18f2920c60722f548fe3538493247b07442a947a781ae1e9a91dc68506810bf617e825f06d12b962ed856b0b9d2b8e2ad85e70b4a2b921afc35f15c548e6160873687730ee4279843aa46f442c01752358fda1a32919c1fd0c7d0f5600f83d48433178410c8e56a4630844917c5e10b0545b68b6802ea2f311cc8bc522d84a2094c03e8362a45711cc2358a5aa29312b48a452298a7e06fa913c6b10335489634f86b29bdf142c6f74f6581e2068c7b252238cda33a2910c5e90b7d45862b59160a43f0d144cc521d8bfe296a90dc08d057645ea90cc1971a0a066290bc6af033148561568226a0b3195482c49ff95ee297c1c289fe9bbf00e41d384451bbe484e0628068a4230aec13b520f88c60fd2906c349241708cc1285209878615e28c9d1930c51481e1b5831b074548160df86fd0ea5480e07a812aa40303d40bf51ff86de066a8fec1f304dd39762358e5ca3f7103c7aa51f98066019a823c461208d47de20c84f8a3eb1b4c3cb47a7854a1e9a20fc1dd04f6107a169ce211c360b4c70f51f39c2a385c70e83a11c3d47c638b86f28d0317842c043518d020d42428c0d510a147be07f813aa3db03840eb51eb88d20ecc1fb4dc98b1a372439c87270b6547a62ee8c4ca33f17648cf51e788be17f28f2c05f00c20caa275c5df09d5478e358863c96c703dc09e47b5826a05d231fcb630c7e1ed25b1cb630d191f5633787d49bab033c6ea8068a3c304cc19d4f2b891a3caa8efc1cd06c510de02c8437043d47760e2836f2179476e2488cb1153a18cc1798016a3b3115424151d78cfe1a4a8eac6a90b05474e11880c0a3a30eac1ec51cf86d60d4c80251cd868a472e1818685239308cc19c51c7842a158c18ec31d0d62160a8e2c491082d1ade33785f10d6d470e33186570991234646884db12d947068798974a37f14740bf8f7f0f45189e21f8626a31b463481e51bd8bd233a486d843d0c4546ee34291b98ad616727a3c45703663d1a39ec36b0e7946de1b582150e7946d621884f8a3670d2c8c8c1c502f53ca61a18f288e7b0d0c4cc47378aae1cdc39e91910af546c62f4839f058240f28d7c36d05d61b041cf51ad80b238ca054c0d7015141f602e907ca35706c425c8dfaa353023415c80c0a34f103c43851a581e606840bf494d880611144a651a38a7a069c7c94703806a1c0a8d0c5cb1f29467e2b285cea33b0ca4742519b819e01a28ccc6e300cd465e2e58434a32b03340dd901b00cd464e66e868ca32342b40fc825b0525463e2ef86c105d618d28c6c2c107353c6e01d8f1a98fb0a9463e518b828a462a8b0c5d722c144461b9911096eb0dac5ba509586e642528afc5e11f550a5606382949f2f17848af415b81ee056a42dc14910b5)))) (q (q (ReplayFast.packedGroup 6 0x1a4e349886790ce227c282888690df225c266889e90cf071c33f48639152411445a46938112022c0cb467f8d260224045867f032d2106044808d11dd11fe00d802508fd20ce06b841e8d271a4c401c8990a06221a349c35b017a023c0138023011622e468c84ff027619543318361039a1524349834104660fda349c69310fa218c1bb88408d27008c09d808f011220cc1bf886f10063614433467f8112009c011801b004a2a44091447f85ce087a1adc35b11610d8634f80bd22d10d6e013835b017a0fdc23f889d0d7a19fc1b086ab12350d8678f86930d5622946a4435b98ae0d8433e835a86c319f41b08892914b022404581690335224e44e80b50112008c00d808b03ae224a44ec0bd004e22c46498c8f07ed225610a8a0c85230224046820d18ce09041484845908a1742449c123032d220613d8e208fab386c2bb8e248f7302f405d808f011a354218ec6530cae0c7220dc23305ce177c1288253069e370c14d82910d5618f431a80e5083644123dbc20d222115068168d788a7314e42a084a28f5b0234047888c8f3b0dc410682928e5f1a9c2a946d58cce2eda367c0e119d9163e292854a8abb1a9c356863c89db27344e285a5138d12ae06880cf1b210f0686f859c83c3076c0f08310875319cc7ff8ffa861f190c188410f81be01c6230849c803301c492888810cd2199c335801911a626bc4de89b509b613744d989a323b60f9c4df89bb075226da00cc01900e242cc00c84db0cce421400cc01900e22de43338b9b121a137453283e7172a043c0868669172622047f587e70cd22e4c5a685550cce2e6c337889b113a362476c83c1061e07ec36787e10a061b5200cc0711102006425588fd0cd2243c48283d1078636fa255c0711102042c333814902a605542c78bbb09da370c62284ab069244d2276c6af0cce19ac352819d0aba0c9c276458f82aa01c4440810b09ba2c7c2c786a50aba1b1e1bf8ab88b1f370c62c455d9b623164126824b048a366c6a18c850f6e3592276c363226e3352255c6670cd631148ef8c32803301c492888810cd2199c8ed80191212243c48b891507ce244448c83a98aaa402420e401980e22204334864b0c8e1abc33386ad0292054c0aa810d021e0ea45c18b7b246643cc00c8b7d1b6233946928c5903960934122824b052616741f282bb11bd00660388667170619a45bd8881246643cc7f587f10e96006416082e3072243ea00cc66916f6199c5c18feb0fce1d9c44087d503f60c3c0fc8d890aaa19bc038923321e6225444986af0d5a0a4c12d8b490782006453e8af90fc213b425543a9a4a2476c44086690cce0f9c1d48bb9174e2ebc2af8bbb0faa48cc0fc855d12ed157e93581cb1b2d157633786af0d5a0b5c149825b04d62b8c5da44df839a153a1d4d25123b6199c1f3810f021a0fe444086690aba22bc5d28bb709be2eb445685ed0f3a19d42aa855f0d960ea42bc87ad0e5e163a1d4c5550cea0ea477d87b90f5e1f841878f868abf199c3348ba505fe37622aec3e7021e043492891db07f2220433486a7083a1f9476788a5173e2e8c45188a11f824024283855f0aba152c3638d570ef20f22452c88124a2476c1f3810f021a0fe432586af0d5a2f2c84088a712de229484e8557175218fc0fc90bd0b9e0a4c2e9846d1de942f61358a8524d60dec0e68ad0a13b10743f387af0fca19b42bc8ed9061e07ec32283a90d8e00643bc84ab0a060f12840c41d0fda1cec336864b0d5a1554804897307c6163c2f28fbd1762173c1358afd24d540263f6873b1df5365e3538cf39b2e03021bec3d11b7d073e1d683d880e301c41ae900880e342041be807124fe420403b837d039e220484e8dbf07f633cc6eb509da1020df44408ab91b6209340b68d9b071e3492840c37d0286220485e908113ea42748e2806b0dc61bfc6eb854109c1471620184091b7542761be908113ea220484e9189880636fa84ec46306fa42040e790bd0286220433486af0cce1ab4335806b0dc61bfc58e89a3162a138429b863f246612840fc895b01d642728b5c2a1105942f63348035008649d21bec37d217937660fd8dd89b8b11546e250bd82860fe4440807d18b200d403586e30dfa042c0b790bd098a042c9245145898a47aa85ecde7234634926abc40f1b7d0df685e803506fa355c26283f9028642f403588810dba3e34672912d835e37ea85ec07d2103220462c4d5786fa2204323864d0992058c6d8437d8cce2204334866b15922e0c5bd89af0c7e01041be4d1181ce0a6a1bec07d07f2050c62c8db100d60d3c0b186dd142633947c6837d1bf527b60689188839f1abc35386ad13da34440e7807d1962124461c91c50a9618cc1d5924f22f134460e990bc839f27b444081cf0c8e1a9c3268d57225a451406090810992153c0b08d10a28b1a9c294848f0a9544b6045808d1a0236041b3884ca103355c4f681cf021602ec2928529038e485c7a6924502dd355e4f686a71aae49448b55009910236c26abcd57170a40244f090eaa013199c5c14f998d4e1ab431a4d578c8e193c117905c93eb19a41e849ed910227b433381cf02161abc4fa90bd1a4a3a5c6a48d571ebe005a6abc2df071e366a4fac14302161a9c3569255002e3d7c16f8d110c6a058415d82bd19ca36044fa8d6493db22040e7810b0d5e01f492689ed1a22) (ReplayFast.packedGroup 6 0x92c126835d0faa1614710838f1581489e23782011c322ad41f784b7098a38ac70a92271c3a16647188e2f06b648f49228e2901ca474a922c459248948f614e82a5247949160d1805f2262151430d84071bb2121a91ecd851c41489e1008e1908de0fbc2628e15034612dc55a858b242b0ca47b09214a3bf08048ef8e18a40b102471551df829a38aa898c0d101aa44c28edc62d094147667b4904aa3730abc45251878ad6172c2ce516999b637c2879c40b21e5458606980cf226338641008df0a13b0a9484e5105881a38aa879c45720f942f637c8df0a16b3884859c2411c45427630e82d493fb12e47154511855e114c237846308d217ec7168e291c4e102c06889fd0a22121a69dc0d120f92f2e23883f6910311541d384268e9f0af423886108403080437cc2451c450a9e31088a88403080471484130df10806859909d06b603842388d3b1c3e030484e8e1d1c5e0adc71080d70c4229440ef82a71c4a386c3ea804504f62a9c3a782008df3387484e8d3b1c3e077c71790b301c22f2c676807f1c361f5401080311192162c77387310df2388c100824d1101427684e90b397960134070900aa13b38bc70e8e311c4a4274715840114a2426a84ece2f0c3a2e6a84dce1b0faa372243bc877025d3bf61fc840507e20eac7124d3b88e203840468f7699470ae470f8085056a388415e8e3100be0a7405f80d708b2187c8478af30e563dfc2fb85fb0b761ad47138e2d0a6a139c27b8e1719460d9c0c147cd9c62187c22c80d70b160a7405f84b707ce1f3470a805f035e393c70e82b91c3e341c38785f70bf616ec35a8e271c5a34ec5b74e4f835e017c1948dd11f92404c81280130451374600780111ba11f361f587cc9a770fac12d8cd71c6212dc2c58085053a02dc262852509ee385470b805f0352393c710911d210638a42dc861f01ae34ea727c29d056a38740ef832904523db46d448198c3e206266bce31017e02dc22c845f08ba38a47168e2707d60f9c7158e4f0ad6458466b85250941393e1f38b6b0a4a3bf4328905f0be6393c5d9477b88ba1dea842c1012261420625b90a6a0eb318462f845508ae389c71688ef23d540b60a1814b0272385280bc4b71c3238ac0b78545098a38b422b81a70a413f0620680cf0dba1e2c82581571c32334c22b853b16993e1e2628e2c9ecf115c83a4f1f87f2030c7148cd301ca38646f88e2b1e07055c8254efb9c4608f470d4eed8b1a38ba76cca511c35394e02683d29ca3004c4164dd98f1e1e2c7cf8e529b0b038c0604d63810a0aa47e44c9780e6325c6a8c1631c4534567b38226995b0a841538e212136387a039c16100e632b4714407382ca04d422a84591c4e38c404783b323d61924342859900e644ba64bc177066238746f8813502860c9c05384531c56318462f8177066a0cbc6568e290812412c85386dd0b16325a656c13502860c9c053845318c2317c4e38df102ee0cc419a832f1c3a429c514858b10ae103c7128e2f20721b7464bcf812429324e1d98ee28f931f2464b4c8f806e30ba62bc4591c6130be0688068979705b47114b9b9c4209347114b4d81ae18842434aa784f60b42552c3311c452a460428eec94cb089c3d58f8100063c0a52ec4f716d522962c6867b114929461258e2293ff06cc0d58e2d09ee385a34cc1a51c3119ee00180110cf5164e2c5846f0b32387471782a106b61a6453d80c11c5203846f8840b13fa389c2c98a5093fb021c22a90f48b2738bc71480e11be2102c2cc8e1d0b16318462f85931c2a27fc1948e25242a3d9c530459387c20f9c1ad85930b1627f419392151f021b748258069028600c409d810314052946237835b0d3203040708df10b3238741508649098a27a234cce2f0b323874150858b0576182c3038e1f010a077c77387b1204a1d4452886991c52188422a82d11c4e388c13d86491c36131412589e91be1294623783e70a66152471484551fd2389a4ffc3ab0b32420c6d085b90b9647ca4fec1411b3a04042cb49e99c2a336c85a49e5847a388a4e6c9cd1c3217bc4edc0ff0356385a4e6c1a1034e385c71684c518f51f36158845907de0fc425b84c50b1638b471586b5036617ec67c87070f99271e0b28e228847108c4e2c38f034a48124c5c375013a067a26cc4d912b3299426e84d71219253e26d8b928f3b177c173879c92872a945774941959e24d61bd8a82926728fc48dcaf106ee2a9a484c90913fa0e1452e490986fe0dec4f348fb93fe0dfc1bd89e891e723cc49a8943070a2562479c93312820ddc4a748ef897e130c0f747d381ae1f4a472cc6516dd238e44c88f311f5226644c88e491bf27bc52848dd819a405a46bc38f18812346468897491ab237447148b5898e1992456c8ad1ca2111471448ad889610f471347e381a21f8c45448ab818a262a0e7c0530cd2073a454c43d23b1229615790f488ff11fc14c489f855632b244ec5ff2371226646a88d6912f0dec1bf89e48a6314c41b080c0912703948c348878aee2c5243ec37f13b5219e5118863951a0ddc56c484d9ac60f42411c40f0b0119fe119825686b70d6c33f8373023a3522349c347185d0d6e047808901161a4c0858867244e200c45c850709fe197c43e808f011a174c1ad8823109a08843ac8ecf10c622aa43ec08b011e345445c869f017a009c1f78c39070d)) (q (ReplayFast.packedGroup 6 0x1a0c2fb8e1d06520e6471681df0056164c1fb84b7202636a421083648b27162c3bd863b1c621cd42c9876d14c63862341c46f08d238b42788e268bef021439c81011c2a06bc02f81790d06214c7898d070e1e00ac014872b1c62276c2c58b6f1c5e389c30e85bb0bed276e0808e15035e017c39c8fc90dc200ac1f883f91c46091411e8df1145a386a395c2bd0b321722341c101005600a4229868319821664185913f07ed1a0e718845d19fd166e0808e15035e096c042805f0e7200ac38d8f890dc23e7c429859b1c3a1a0c15e8e3108b238a43958eef1dd238946f88a611c5d1cae15e8e3108b238a422981010056335c77183ef1be20fe466d904a8d07114c0808e1501de00ac0118029018217242cc8e3108b238a46698f1f1db638641f78f3b1be1172611c83f7064e12dc6d4459b8e3640940ef82ed8652088a080c73901de00ac6308c5f01fe04040818e1701060bb44ed85c91c620adc15d82bd1c42387c70e916106ce01842cd90311c5a1cac7138db708b63dea2cdc5c90b3638c22e4c2ed0b92388415982b51c3e387434187311422162c7734a1185da172471082b51c3a03fc70b82b31c3e0d9c08080bf00560fdc5b88e2d1c5e1ad42c68aac8d0703fc70b82ed0b9238841598e1f06ce0ad470e81df13b602fc39c80ef00563f8c7bf8269030616e42dd84e70876389a2e4c5c91c3a372c6f8805d01fe385c17682b91c3e458407782310d0628426e5c0ff1c2e0bb42e48e1d0572387c1b382011c320e3c8b0841f047e386a2e4d16113b603fc70b80830b9238b422f8f3f1be23bb48b08dcb1db13cfe4ed88b51797441471748b5a37238ba2e4d1610e7200ac00e80290b92116422e86831c52389c2c584c510ae469c64983f91c4a37c4717861d14c2426c36e86e51f021b4c386822705a216cc19382790aea04fc7118359043d1726030916113b603fc70b80830e72097436985c91be2080470c85fd8f2e187471745c993b603fc70b80830e720bb405f802b098a0fdc1f7858b07f243d22cdcc5f18c20404081859685db17f423885fd020604046308c5f0b2e00ac2fe90310bfa3d7c07f8e170b3638740158101020622d47dc8f8901de00a46308c5f1c5a0bb47138db706ce387c13b85c90cca131c5e542ed9c2e3cfc03085b90b960bb470f48b598c2317c8188e2d08b6389c395cbcb0e5622d2818c4c517953ee62fe8f5f01fe385c0d5859b1c3a0184041810302021ce4015802318c2317c371885308a603048188e2d1f72115471384c50b2e47aa7dcc02b0202040c2fe86e301fe385c0d580830e72166c70e80611ebe214c01184530182318462f8fb8a063318462f84571f73165c78f88c89ebf008c06191310182119c71445fd804617f4656c0c3226203042318e288bfb38c407f8e170356166c70e806101061ce42fe868310a61c1c65684b701fe385c2628e2d0f2a139c2788cff96de389a656c0ff1c2e020c39c81ab0b363874030868304ba1c3c67f8e2d1dda1ad439c91e70b7232b267fc02b13251a0e08080ff08be11747168e2716e247aa2fece310b36387403080ff0056008c2c58cff0ca61a0c342813f195a17f4229845f08b238b471485331da6215a2fec5b90b1638c470b81ab01061ce4014825d10a61c3c7c486fd0bfa1ad47168f5f08d648ac2ea85db04dd3d7e0a181ab01de008c06085350a66139c29b81d1030638641bd81c0995b03fc70b81ab0b3638740308739005232b267fc58b1c6203fc70b81ab0b363874030810302021ce40148c6118be19942b58cad84ee387c0ef8367195a09a42dd8e27152200ac2298434995b020c39c80ef0e823f8c7c48af3030611742738b6b1c4d166e5528103020200a46308c5f047216562ca859b0cc9171e0158029198216642e3830b1ebd1ce667f830b195a1ce40158c6118be0ac41548e311c3e16642e48f5f9f722f2a76dc02301ca3d7a67fc739005233041588e30995b1ce46568e31054a42d2656c4710e720a740118029018209dc70f829f1c421664308c2f30c211ce61568e1c855f0abc718846719591cae23685c719fd14462c682af105a1ce438c872b0a2136762b785e5005a00a46308c5f1db638540a08d9d07da1a0c1f381ef22a53b6e2c58edb045a387276dc1af2262076401282af1db602140438e1f1c4e0acc0f384691c3636140608df101ce3864416814b1f021b748244edb855e116489881d90f61364e22c845d1c5242ac713475388b20ac47e445c587f215142618e2d08ae13ce5a68e2e89870ecc23483f90a8a11d47178417169a11647188fe91b262dbc3a985b90b96171449d84f31c36387c2618bcb0c161f4e03d80c08987012c3108c6118be130c8ab82e903d619946608307043e387413c81df0fa51f5689884751c4e22b422a84808ea706d43a9869920611d4e71781f907f2104471287d50c4215148988475071e1e5c3a887530eae1dbc37e87190b663b6c244858b1c2a451445650319be2055c1c7806c9e9711c415b835b1b092c2615b9030960f03344e3c15700cd1616155914a876f38bc91383b31c4e0eac71283a5076e38a445684551c520ff489882011c3238ac2a28b0709021e3c3be8f4b1c360924710862116121afc2a943b7a44e0084072807f076e271c70a43b7a44e0eac7128e2b08020394010807f076e080470c812502e2) (q (ReplayFast.packedGroup 6 0x389401c8e2f06b60fe423184750182222c0618cd31c4201a470c861d23ea1b920e0c3b31c5e0d6c2078e251be2118c0968e2114c21b747c081c1018212547f485cb1c3e3b9c2c58614838337c4717840f1c4a0d6c0968e2114c21b747c086e122c20aec70f80851dce1bdc2c583291c2a40c47168cfb026337c4053840f1c4a00e41fc80690dc61bf436e8f81015e02c41ad8e2b0046117c718812d1c4204c44f28e1d04ae070415d8e1f13d21bdc19385ef027238640a1818283830d6c22f8e31025a3884053840f1c4a00e41fc80690dc61bf40578e2b22f638640ab81838a7a0e3c0e04131825a118c12982bd0b32030424a8614825b03ac58441099c923872080c35b02020adc42341019c3237c4710810108a603047828e1d02122b7c2cc8614821338646f88101024a114c6308c5f0a66166447782390c2a38ac0b784950d721362080c2bd1e0a387202fc46b09ee10ca011c1011c2a017c39c8c6118be04b4098858b02120d9470e85991c6238bc0c18e17010606a4011825d0da61c3c8598e210c3a42741bf85fa804704c41b28e1d0462008c6564183820a041c2ca4109821237c409681011c2a0ca4095c6f91c3904260808cdb0212029c5e5904a8213114c09681011c2a04ac71484551c4e0424210412b8056114c07780af0202385436e8f8d025612dc1f7812d1c5638bc25c8e2d04c238840c184930a65060e37286d3014e114c098812d06ca38742cc91a91c62387c84e837703050d96096810106523852130c1011c2a008c258413182023854077802b02620fdc1f884b706ca38a42098df119b6098405780a702563da41dc426186ca38a4098812d0202385401182611c4212c607590df08430ca470e4261805604c41f883651c52104c6f881011c2a45840d7826086cb040470a81af005604c41fb810106ca37c466d913107e20fe425b8e1501de0e668ec812a86cb00ac09883f71c560fc41fc84b70202385439c80ef0046080420891df1c3238bc71281a30a8a49140958e310e263d2c38c8e210b8a1f52130c02b02620fc41fc83f7096e040470a873901de09840958c9b1e26000c8cc42618202336a098c1011c2a1ce4077845308de11a42318e2d1c4e38a40d88087226204c464d822984c23852098c1011c2a11bc4fe8e2c825b040470a873901de04b4229846f08d2118c7168e271c5206c4043913113fa404a096c1011c2a1ce4015801d07320fbc1f884b70b1608a4714812d1be2080476d80e51c3201fc0d18231028621dc70e412d826238848b0802b07320fbc0808e2b19b604b478986e3105e38ba098c2291c5200ac1cc83f107de008c09880eb11162c2483d8cd6845300ac1cc83f10b160fbc0808e150e7244c42108e2d1c560edc6f884b1025a336c2048e210e223c4c1b28f530dc63874033800704510ede10083b7029a3862258c02b07320fbc7158101025a3c4c66d84090dc6166a210d13100560e641f8858b07de12c425b81011c2a1ce40778c6118be06c422b90130106374470b8e1d020a16521ccc10107f20e6478986e30b2637c42108e1d06ca388466d859ba2c2412a1dcc40f19b638bc81c8e24821304040148c6118be116422b8e311c5a33042e3830b14ba0ee408443658046318462f8131056a437c4458d9306ca38a2210c5931be20e6478986e30e223d4c1fc87390a36108471080a70261164e1cc87130e320fe401182010826104470c8e291c4a38ac2a287d50b8a38840988f4b18ad10861fc8739084201a228dd19b0843001c111412d8202385407784b719b604b21ccc1011c2a03bc0d7812904c3477c8b442258cf61eaa098c1011c2a017c39c80ef0056089415b82b5056638c470e8e1f035e02140988fc9226238a41308e2f0b1a18ec7a984130e2237c466d8a4e84c30fbc1f884b70b1636647b6863a844b040470a873901de008c060888b1b0a030c0738e291be238640a581a30252098478980030dc64814033418383063884112838ba16638721b2c4551c62389c2cc85c70c2108960808e15035e021402f873906520894229846f08e2214c7168e310eda36ba112c1011c2a0ca40ef81831c4206bc042805f0e7203bc015802302621cfc3b58fc904d20e2c2f98e31056e3d2c0608df101ce38640a58f6a8307040470a81af010a017c39c80ef0056060c70b83651c4e0e6470e8329044a04c43b58fc914c6115422d8e191c5238b40c28eea844b114c23784711a0e38b41128e308733060c70b8107020a040470a81af00be00a46308c5f0b2a0e6405f845308de11c411c8d071c5a38c41938225844a36ba1cccc5f18c2060c70b8105020e16541b28e27010a00ac01483f707e2276c25b83f908ba0e64718832719810d960c18e17020e0414042802b0052318462f846906ca38742ca83f707e2276c25b83f907320c9c6608e231c6208f422f8e2f1c3638b430e8a5d0b7229021ccc1011c2a06bc39c80ef1b321c2c3888f131fc60894371838b14c638641008df1073241ac13443998b7217cc6288e3086cb11a40c18e17020238540d7808500be1ce4077802b03be0ca4098873f0ed63f24134838b0b72297437b8e2d0e6a146c7898d9882633e7c81281310fd618ea0c1c1011c2a06bc12d80ef02f2166c0c184e70d0617dc1b28e2716d616e48f9436581de040470a81af0b36060c39c808509ce) (ReplayFast.packedGroup 6 0x8c3d887ab000e0c9c1948f8b076e38520e0c1c11c4e021c7188163016601cc70e82a100c237c48b0805d0c3a163411b8d41155e1eac1bf874d213908de23181af0366069470a8e2d1c3213142a48532838338c40b180b300e6387415080611be245840e091eb0f8e0fe47178367114a13140eec1b31c5907060398fa101660b0471882bf02c6387415080611be24584011858b03820fe41f38367028222d434289ff230e2daa0e0c073016638c40b18e1d054201846f891610c9212dc7278e15098a38ac71681b31c5e10344524163816601cc70e82a100c237c48b0836700c237c405980731c3a008c6308c5f02c604e409d8327098213147158e2d08ae117c22d8e291c62389c717835b07663e8420682bb1c3e1bdc7c086dd233629840188e25223e3d647774163815e01846f880b300e638748b080230286325c0a084c51c5638b4717840d08421c94711816303063862039c07305a60af471880b308ee38a415c8e1f053a45840308df11c5e102c0ee82311c361f1c0e0407385a60af471880b308ee38a430f84590572387c042829d017645840308df100460fe40ee8e1b03ca38bc0398e2d055e162c1f38237028238540d78ca280e701846f8805d004606cc879876900621e2c03941dd810a017401b827b03ba01a436e86e5203a1b4c641898704020b3c1bc85eb0ed111de16982b91c3e0af471880b322c201846f88e2f0c3a279470d8a41040216e42dd87511c4e1b848238a611c4907060f280b300c237c4169829d017e02ec0118e2703822984712805908530eac01742d385a638a41f4c46306b60302169c0b3058238bc1ad84290181080614f8aa6816738840598e2e83c711d41ff88ad0fc60e9c61785e70dba1d542134181a05a3862095c947185d02ce1c580b306b616343648e30816702cc718835b00c237c41008e1d025641ec0608e1f03c63b9c39a8f810e0e1b740c08061220a37c2100c201016638c41ad82d321bd0ede0a1813885a7114c15a835b0046222c23783e91c5238b416980311e2208d46ce42d380c237c415a835b111638a4205861b226230bc3738719090e14ec7154201871602cc718835b00c204ac83d80c11c3e078c77387351f021c1c36e80611be23bf40308df10303412c0a1818119b504ae1ad80611be202fc4458e290c3614440ef8e1f19e2076c70d40b386b61b22055cf871c2901ce01783ab0766389471383fd115101865cd8a5100e638c41ad80611c52039423180c11c3604ac717861d053a080470c858d03b620b481287510f2d01ce1ad80611c52039423180c122c20b041008e1900460af415d8e1d1c3e0e3c5288e1b04a20b4c20f80b3064e0ca423b8e1480c304ac71786210402386401180611c2a12c405587570e3238ac2038b4d0f3238b4262814100e604ea055c2010f2e3862030c4b11c5602ac1008e1903460a840308e2f0c4245841ad84071ece38b41db84110a1e115471384c323ea1e4a287c2a100c22a8a055c2011c32068c150806122c238bc04380ab0022389c1d984691c56101c0a68b4d0f1e376481288428963080470c85451c5510a6710862122c211c42348e311c4e10a40f281ed1c36332c70f442988d2389c2378e2d08e238c48b08023036642f4205805d010e0a94229881920fa338c01883ab1e210abe8598e2b081211bc02e8c6118be388421483f7098a23bc70a8cdb0b361b743708f8d0962172470b808b055e0302258d13105720af470f8e31035e02143a944298756389401c83b31c4e38ac20487e30c4238ba157c4290046388471182af0286143c66d42af847a386c37286d3004612c470a83310eee1a6415744b18dba08f470d86e50da63e3405c8c6118be06bc157832706660cb4840812e855f030c05b82af04723b1c83a8e1f19a6301470c44299df600dc061806888430a848b080230dc24094825851b0286274c66d43679c2a06bc4f443658aca161a0f1cdf122c2388415a8e1d056e38c42c682b31c3e3b9c39a8707019a38641b28d510303008c09d8139096e13141938e2d0d6a1e540c084e703c50d9670a8cdb22c2388415a8e1d06520adc718858d0566387c7738f810dba1cd478991311c52028c90a8129096e001403583f9080a3d5471242af80ba3b1c3078e1f1c36021415480371f1509862ed829a83c73c8470b41c1a352387c37286d30dba1d8402e835b0182437c15e8e211c62458430e845d155e42741c1889e814f38bc1ad840f1c4a37c40118e1d055e029c71381c11c6204b4710825714c21b747c081e31c32486c70f86f7064e0ca42f78e1483c7458402e8023034a078c4f48e2d098a29520f1c1a719f907060538e271c3a0abc6f8840f1c4a0d6c1fc846308ea11740e080c10186334c34c88b4838338bc70e858d08ba0e9c6f880390382387c1598e2104ae458453088b50dba06bc7c08e15044e0c9c4e641c183be3b9c2dd87311f023f8c6b086dd04d210a4035836709ce336c7a68e16814f38741578df1081e389401c8e2b1c5e0fe40118419038238c42c68261016e078c71082b305ba387c77387351f021c1c36e8b0700d201ac70c80a3014e050c66d89650276075c71684b70a6e1ad429041e39c5e38742c68df105824584530861d04a61b7437281f91f021d843698ee7105a089c84e82d103c60a143a2837f0e66170c2fa4261881e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4262f082111cad040622b81b30ed102ce44c88e306fe0e1447340ab86de0e7a053c3ab22fd01860308e8f04fe39c2030c28104fa39ba018c2b70c5a0bda011c0d5131100461b58f28801f2cbc6758b311685001e306861508da174a002c0ab1c3a42cc71082a30022001c06180611be2003c0028cd3006204a2002c00f00c2040400380ed0046389c70c80111c2a37c40848e1d000a1b747c68f81014e19243e384b70b1639443c2402380223854030845d08b6008a002ce19021238740088e1500c237c40a58101000e03b405980c300ca058c1dc80051c4a3bbc7aa858b096e3c8c789878482133bec0088e1500c237c40a581011c42001c06190490dca1b4c0848c051c3d042637286d3020238840598ed50bfa38c2080c00f015e004470a8007018601846f880eb01ce38a470c803102960422059c00f064e02cc70e80af0022385400380c300c237c466d8f6a81670c9c05780111c2a001c06180611be2279470d80311c52334c70c814b20923ea436e86d31f1a04bc25b8e2f016638c42cc810119ea04c471640b3800e00c471480eb1c42334c70c861d0f2d00c60308df108ae11647168e310b320aba011ce31020238b2007c0111c2a001c06180611be206bc0078e2101ce38640a58109216a003e00380c300c237c402e80111c2a06bc0598fc9204a3e7c3b486dd001e02e40b18e250046387419487ab05da162c0098d99096e1fd2011c00f002238540d780611be2017400380c301661da436e81631c4a060401880371c36079400380b5004610a20c0c00f002238540d780611be2017400380c301661da436e80231f1640b470c818319a5058e0308df10072001c06180611be2008c11b806519a60602059c011000e030c0308df1016604a61b38e1c8167001c00780b31c32334c07480611be2021470f80030582030c763858b1c5e188420580690dba1b943b086d30b320b5471886370bf60dfc41e40b380c237c400180111c2a052c291400f8156387405981631c4a008c0428e1f03da021c7138007235a386c0078327002238540d780c300c237c466d8128830701846f8800701864814034412982523da482441638166003c0018327002238540d78007018601846f881631c4203ac0738e291c320ffc0a581f500cd058e05980851c3e003c19380111c2a001c0308df102c6334c70c838f12ad058e00380c302c61b943698e2f0c420b4413c869682c7018411b8df08167004470a81af000e030c0308df100ba1da436e872102c602cc11b8e2482c7004470a81af000e01846f88e2919a603ac70c8e21071e2372059c0111c2a06bc0308df1000e030c05a802318c2317c711832d066602cc70d8037240a41f2059c1e50f9102ae0088e15035e001c06180611be239241148011800e01846f880ab01ce386400881571c5500460b18e1d01663e0400883270dee387c0558cf11eb6386a0b1caa5002302ac1c58023027202cc3d080070156039c70c80eb1c52004425b80c300c237c42628e2b02ee38b40d38cf9048e01b470d838106fe2682059c6dd000e02ac0738e1901d638a406180611be238ac2048f02815738ac0308df10156103471740ab802213147168e2b00c237c471080ab1c3a1084392878f016638a422b853b09e502ce00884c51c5a38ac71080611be2001c06180e91c32055c0d381828157008c0558aa5027102ae7108011000e02dc0308df118c2317c09a84c1098e131471581ef1c5a08e4660858b1c6238bc22f82a51f8218743b086b50bf5004601181410276325c0a18327000e030c05c80611be2318462f80111c52334c0758e1902ee38841988335065e387485382a1034a162c53240119c56008c0a0813b192e0c9c00380c3017201846f88c6118be10240088e2101ce38640bb8241066a0cbc70e90a7055a06942c5822480e71334564401180c211d4011813b000e0b046a880ec800f0044003846f03b9001e0088007035e3852003c0ab038238a40b180b300e6387415080611be2008c0a0813b064e050c0ef86dd1f021bdc11182271c3e001c2c5808d23d61fd40608e271c4a0aec0f18e3083bf02ac0e08e2900c237c40599161046e412c71283f9209d02ae00881af036602aa008c1c11c52058c05980731c3a0a840308df122c2008c0ef8e1f011a0b4c712803907fe08dc83e867b0dba1b9404380110b163e043d086d31c4e47ac1118469064e030415d83291c62388c70a8c7d027217bc1bf901685a7077c70f808d038238a40b180b300e6387415080611be2458402e83ab05a63f240438e2708d2030415d8e3106f2162c3e6867b07f219221bcc0731c3a3bb445342d383be387c04681c11c5202cc1bc82d307e203041f782bb0f990b4e1bc84691c4e021c1db83f30b160b4a1dbc4b7016601cc70e82a122c201846f8805d02c611a47138087211e1c742378e2d038238a42388e310d6a33e471541df838238a40b180b300e6387415080611be2458402e808503be2a446838fc90b16351438786e1046e38941d583790f8e23247138e310b76187c3d3826906f617e21bcc0611be202cc0398e1d07f2108211bc03907fe30ba0e0c163016601cc70e82a100c237c48b0805d08c60704717835b01820aec70f8085046e3f2454886e10b1629847778e248383070471742d382c602cc0398e1d054201846f8916100ba) (ReplayFast.packedGroup 6 0x30760e98c1c928f14944a34c9785e202aa647c4310b9930f63ea850b0a2a2c8a504c25b0bbe0dd47f840ab8d86073405548c186a623024f9ca69163e0e14502487d8bd230f2363c6c7163d1826304860b0181168e43e89f310fa168c52949c58c1211a452d487d938a0ddc43e8a0898ff0d743894c7d89de2ac263cc2d71de1318e05b82bd00fe094a27ac4f518852afe79091fe956f2adc2828abe98c30b243af4c5f85de29aa588cb110a062c1262bc1f91a65314633583030b8929c66fc8a70987b1b5c91c8624984712cc8da802e9843081486085710969060e12d8182983b0d740bd4c1b8bb61aca60bc3751289304e090912698071afc7fa4bf5846a43525f9cd271f892f8607590de97bb03dc09d4bd9a10a04ea5e5c6c31e392efe2d5923297370d541b586c303a60e725bcc6c107b52dc6361836f1fbd2dae2f3908c965f16945974b3181421fcc2194b2f8cde179c3af4b29834e06f2593c1c702e92c968ce8e589643179c3114b098b9a174c15d91fc820f041c3e845bd8b7a188a57fd0c312d91e06220878095cb3e8c1494ae381160302570c6a70a952b7e23491490c912af6208893d809a20ea473c67111cd025e22a8441090224f404b46798bbe32c2113c67922d9078e11381e2954f010c1e44aa58d52154a25ac69f0cca12ce25a84b3005d293657f8a4c933315944cc871095471ebc3e28d79088635720e8c66f15c503b60e880ec95233b2c5db49fda34a3edc4fe45738bb615cc13685ce8733053c1cc4a659d8e173a460c3711181298e34b833888db11b48cb42a781ae0ff415342ed835e0ca47b082ec94bb02347bc4a5589721ec2528d03317ed293e2858509164916f621e85bc94832ad47834a25809248da508c5d70c6913f621784fc91b3236450984d5144127fe60d8c230b3e303a4c2c985131a167c4bf44fd8a4e13f24fec035019a054403249e981d612824f2c6a921c11cd62f88734931317844c48f971ab127861a28c7893b7195c330859c93b307e449449d384da15cc4ec49cd80fa1ed24e2c87d14e526b635591e2931326242c049a1957a16bc57049998c16296a4c4cb61043616224c3c00f1d59259604184f108b642c2107c203041e00ba4abca890b4a2a124a3c4ad099124ee330830b21212436122834085530ab41548e7892133b1c11c82bd233d23be484893283e7198432b865d0cc607cc7d192110b39239e339866d14491f260d087c88e5719d4395459580721652176c2ad05d919de33b901486db0dbc820435f86da0d7a471c0cf209502a622c80a88fef00a43fb48dd86de3eca0bec1ab02f9220621e88809193102c64743f38c960fca399c0eb0e65137e36184de8e9f16643a7403181d600c23dbc3590f6d22d692f926e915b03148fc44eb85d613aa454c033242522960b091ec913f11b48d04899829246aa10ec689043921de2ec893a90b7175c90e48538d3e403404d484786e644a2421c0f110b520be18591329033116485c47f7803a44f20c6c6ab031901b60ab806c8fd719ac74d46f98d3e360a10ec66d0439134e37c84d28fc717847f747d596422ca42868b268f9b17342e984711eed1f2606381bc8f6306a490147ab82d6224a3d3c37522a11e5e20a90e704220f423cac2bb0b962bb23c9c0c918fe024a1f9c6530cc219641f9478587563e123bdc5e5207d0bd636082f50bba490a3bbc7f5082d16ee1b785ba8ed708d40fb475f99c21a323abc10b215d1d4e1a481de8e9b3f743dd47458cd2377239fc4d521ad17ee06985fa8e7317841b682e31fcd17c639c8c170be2307239cc5e90bda304a39acc1b1846179c610473388ce476a395c55b0be2164238ed165085e0302389c36d20091c462e985cd0e1f0aec30a47078d8630c237cc6f909a243da37cc8fd09aa2c3a37bd2470c791a6607381d68d07047461e43658bb20d9233dc6d70ebd15ee01f83c523e20252187c1fd0f5e1d6c187857a8c7734dc792461182521672300c4cd1ded17f617086c1015517ee4e287968bef2c6c1e18b548beb0bbc1d141a3834606f22f9c15310a117be0a98cb68bd7198418583091ab237922e4c5a10cde40022e3cd75026e339a1ebc0571fa60f5a2e2ca2907dd170e2f490ac8b770d2c68e45a793c22b222d1c377070a2b0a2cdc4610865147622d853d0a39165620191a320362c1a2c9c0f30e05148622d8cc48a37066c02781988a2308ac799450f84be26b2279c0fd1f9d131e1a7822f2225130e29484630a990fce51483f288431afc21044b188da1c7a007c00f0b4e12c42d785a9180512c62d38c0b0aea169c2d1447786b24442214c5df041e3f32210c69d18c50fc68c1902b16c2356483043b98d82177c175863c876f180c300438b86e2449419143478ac6422a190c36b0e7a0154794411f86060d1c08f832086f30dd40cc4367826a08cc1a783368667160c3588998865b0c0c1a38f3285a70dc4106921e844f133c11384db16f10abe047846b018101860308e3b1c6a09ec71c42298d521ac41cd4227899e2e0a112c50917b107d65df850d17b907be5f08bc117e5078e0f1891683db380c0f68e4702aa37da0f6c14f029237ca0f1cf9d1219077e361836f17e907762ef849c838317842c341838bca467a0c0c0f50fed058e1c28a8082633eec27d412f8bb62b9414985e51a5104a633086530671)) (q (ReplayFast.packedGroup 6 0x2e4e10a921e94c718344dd8bb917623ef41a2830305a625cc5318a8904be3a4a5c6c2e316e10d9e5c685a518c6012c5c985eb06ce334c5c54b8d98c6012c5c985eb16aa140c5c68cd39fd22922631c5eb00960d9c5e18bc58b4a2e1a5e1c5eb19d52e765cc84db12292e4e343866906b61a742b285d91eea21dc528923120562d6c8d683af16112de62d48baa86cf19a41ad8563046640fc1f383eb10a60fb488c836716262d6c2ec8b230c252d6e10b8207005d2c8e15b9079090a318a589c35b1623395c8158217005d2c067fc850723ed2bc62b18669153903f607e8be2866b0cd45ec4aeb816e02fc24f4a9d8d0a2f6491d47ef89ae2e622f5c04b0bba17ac3f78cb105e61244601835b0d7e2a7457583b715671afc5598d2095d70bcc49a4ab388e6152a2f5c7ef009617741ad83f1005617ac7d38ab2956f01f41a782588bd72adc2f5804b15d63dd48f5912a95d7012c3f7835b0bba2b6e1f88ac180562aca55bc04b0fde17741ad83f100562944559c7f716952946334869d0aca44622f5c7ef009617741ad83f1003a40ac2f586690d0a158c25a8b4a8a370d6c3bb80b90a35290653e84cd1501276e08a912293432e742668b8480e701cc566490b8d0e45ca3f7c39700951dce2b38a408db30bc45bc44978d7e0b9c76f85df06ea1a7434f863d1f962f0a025c04b174e125c4a045c599c62dea025c04b0b421714300c601175d19de5be84d5122118061bd8a848b8b012c2d0849715a115b657585a91581146e8f587cc897b00747c844a783a630e224bc60106920dbc802448f838a0e8a21dc5a9180d0db65288bda865f146c7c891fe85c31b04114863483c31b04302860705c20db406041b986b6123c8c74125a1922e4a03bc6b122b101be2b68bf5005d012e342860106b608cc03b83eb00de0d2417882510cfe012c897406f8372473425e860100ee0d9c0dc81250d0a08cc44e83eb07da10d4524806f02b213745884159a1fe242a092c06f037201dc1b3895880df06e40378ab90b5e2b3a037c12500de1a1411980770c02276c0ac83ed21d215bc35f889d06b626042a58635092e177c0608275057d049603b81b90d0a08cc03789db094e04940acc4c506810496300835b00ee08cc1f690e90cbe0d9c4c08685099204dc2b68485024a3ad41978f250fde1b640f08159080a418a197c37b121e16bc53441e1836a0e3c73586b51d3d01be300807704660fac1ad85e50c0a181c25386db1e4a0e0c1c087e71fa21d6c037923b0182260426080c30a0e18141f58685113a162c2cb832f0876357c6e381e1010e3c02197c4ad0b2e1ab4353863d1fda13e2037c60100ee179436d850707d60d6c331911f00de0cbc6ba44a783721432242c05920c901be303860506b603044c0806f0cfd06e61f38077956e180403b848521d6180403b8ab7090a2bc40dc8233094e154628386db0bca11bc2e244a79e4a1f9433b86850aa2276c2ce84a70cbe192427c89a08aa3180435f835b0c0a181c5598b00890b2adc344848519fe134a247c60701811216300807703721afc2428605091e18dc23782c10aa206d43b9866d158f19c45c244858c0201dc0dc8ab70d7e0d6c2e285e50c0e2bf42428ab70a19121624286da8b8b08cc3428f3913b6167432585c48cf30b9c33c4abb970a135448c4ab78c0201dc0dc835b0f3712448b183e515fa30e203bc2330d0a0d6c1a482f10e26483433f804b0f3601dc68386cf16ea087a3cdc04b069208cc34283e100fa334c683821e897b268c2d789b4837306e425e91cd136512f60dc84bd239a26ba25ec4bd037247344df467795b616bc55d41b983722b2433b81b9159a12f611984cd097919de56381b9956e06e433b879b16262f142d78b2296272d6c2d78b0e8f3723fc11984bd172616bc58944bd9e4a1f943cd8ecf0cda12f233bc1b90a1b2c7c2d78ba683732adc34481e3037214341bd8a7c8a1b3c943f2879b1d9e19b4286837b1501143611984bd8cee14342f289db2476049425e4ce783f23f6a0dccab7170a2e7448c8ef703721f9c0fc875b12522a3255bcce719f62b3c2d78ab695e32b0c2d78af099cf18043448ce7099633f2683c0290612451a67fc60100ef0d3c119868506b641744ed84710c0e03044c080770cfd33f61a782330d0a0d6c82e89db08e2181c0e189811cd133ee3008ce7869e01f4925867f05e60d6c49ac3e50181180649a8ce70c0224d42d785ab07ce2c6a675cb990a0a2d52673c5ab24ad2fe629380c08c0333ec1a481df0c012d9e6758bb88c0324d42d085ab16ce18045fc4b67926a339c67d85ab069208cc5c08b67173133ee67389350b562b5449a85ab19d533e656a8ceb86f62a22673c9350b562ee260ec34f06b6336c514802e8feb0d6c0e98c1d1da62f942a6899307ba1fd260ec2dd1839338e26a890e99c3197c2ce46118d0a0adc3084cdb8616459a66bc34b03bd24d69308753159e24d45d3442b8a4e13e4621842b085e3fb25b3c685198a179430846018d1214145b341b98c021fbc36c867107c208cc1ad81b90ee60b04129806300ea056488f812524752d6e2828b5a99a70c0c0088cc101ee0cf2665c82f228d047e109811e998b143426686da9983430439e45f5895e3d5a0eac1d50be920ce4198622995b0d740ef4145828a3d923e0c2f10f8218da651c5ff1899) (q (ReplayFast.packedGroup 6 0x3042998607046215b45a549fd89e227f2214c375013e10a2537c417148b0f841ec4a3395ca094a499c70d0b65142e1ad850a83c324cc2ee81e1023628cc423c4911566300a285c215108d07d60fa850b178d28ce49985dd02360d6c56d493383c229145198c971462012c49985a115ee0ddc5564a45948a046c2488a6f03c223ea537c6bf1e39298e2d08b86948b0784522460f8096183a522ca45070a28fa522c04b12f128fe5c385a1150528ce0f08b870b42498247dc04b11de168447d4a31809628fc2d08a448c1f28cc2d08a3085c30bc412c82570c1e0af417049fb8bba19a472d479ba11226ca0f0c11b06b61e6c0f049e5a21a0dfc44bc37b13bd078685f804b03c2225a4bcd0c7142d255e4c18213040a25e244bc9d7218e225c4fd41e182360d6c0f083e712ad15b67f4856c93af0dfc1b3499b839a30e24c1c373141a0c94090912492f30dcc6099125063d25ae1f08c1292af0bc41ad86371e560f84771823104a6453415f45fd87ce078a2b6c4f90caa3382286c0b9039217f21b3c38514ad046e286811b12d6143408d85b116f1046e1b3811b06b615b42ee8215108e456c33090948adb14343fa411b86ce14342d885a91756046c28683750bbe16a42d78b9f05ce084414d809f22710d9e02589f28237012c4f9850d009616c42d4811b09ba2a1450d8bab12220ddc8ee8ad08237046c2d4850d136d046e2d485b112ae14344bc86730ada0d9c4c18c1106ee2bd40e6836f023515b64bc8c97072e16a42d7850d15420ddc2b649798b5214340258a1a92af255c831496b962e169458d49578a1a1fd42d485b10a1a0e5c5d547f58b5216bc5cf474d8c0a030208dcf310d1e042c3f381990ece046a363c21508ed1a4e4cd838513ad17ae5f4850917a514362868109009617ac50286c70bd6255c2f5804b140a1b1c2f589a30096281434981f91d920dbc3fa86c3039a077c78e835d0e991a4e2f5804b140a143483c8e570d521b1c779906303be1a4c1ae8be28bd717ac2d8896b0096287c4bc835303be33aa4b5c5eb0b62012c50f896b12f32b541bb8a8892d717ac2d889bb0096287c339850d12d607e47fd87430fe227944bc8ec893cb31545cc496b9376287c17d867320f2395c3548ceb12d625e626e81df06ba24524b5cf2f02161a4a4abd06311e30d4c0ef489588ea309a3fac68920be0e1453846939e3a439c35245eb872e14322a8c4d116f514362a8850d009615fc50c45c181d22b8a2bfc3851505154602585af13e5146e26e890e874b49040bd4367955616a4537433595d20d02199c9e3033d0c764b589788387070c0cf41598ac60eac81b411f978a33aa08dc17905f9045e33486f90ad22c0a025c5eb00960d9c08d8117028605647ba8215137616944db804b1eea085c43b85650d3a19a41ad8233023e0eac88f83352475056608d8367009605642d285b1112a26dc47889a282b3046c2f5804b13760d141818215238e0c74531411f90ee17642b2869d0cd21a14119882f07562c4a08bc11b0bd6012c0ac811f0b4a26dc08b8910823f26ec48a8117823e0d3c1ad82150d260ccc08b8b6082b3046c1b385eb00961a1481f88f110a611c462889bb0b62268a08dc3670bd6012c08d85a502b2050c1d28f7503f2146c33b8baf0c76255a28dc04b13ca0e9608d85a506ce17ac1d28ba9175e2df42f48cc5172a255c2d2837b0ea62b421e4c25f05fa36342e043a582b2050c08d85b1061a0d9c2f5804b0cd21a243428563046640fc4788853190e4504269847117b200841d58fd300fe16047ec8df5093a1aa40eb854b0aa22c7a0acc11b0b6216941b3804b06b60e942b285d902b2244458b834f00fa2d442828b950792095c1178ed30a3505667ba82170bb240ac2b288770d3a19a41ad868504660eac88f8c1d096a05621d2c11b0b621694025835b153a244458b834f074a17847cb923107e224ec32991e0874b046c2d28a9d122216c458b807d069e2ebc5d485e906ce17ac306804b12de0e941e78b510a0a2e543fa8ad105923a641e4857f051e09547398e410de209fc74943c9869e0d6c1f8813318690e962d289110b622c5c03e834f009615d47528e07007201ac36f87db0df60e941e44a9d8b620d9c2f5804b06b640fc4788c8711fa11c406082b7154a418a4f2cf75042e17642b288770d3a19a41ad868504660eac589911f1406040c1a048f18d0a08cc429835b20a24174578411b86ce17ac025811b1eea07e44788bb91702135431d8a8891e3012c08d85d90bd60d6c4788bab122a16a41a78b1b07e201f40998b2719d523c602588771eea085c2ec902b0d3a17ac334835b0d0a08cc1d5911f183a245208dc5eb02360d9c5dc8bb11f7a2e046628b990ea633e208dc11b02860d9c2f5804b0cd20d6c2b18233207e214c2388613153a0be48288b231702339c766411b8bd623c4306804b06b62f0c5d58bb9176224547de85a9069e2c6c03e8b55038e276c0bb83f102361aa42f089e50a9e3fcc2838e41088e3d42496c6c31db923e625984f891e30d9c2f5804b0cd20d6c3428563046640fc4298c8708e2030415b8c63154a24b45ec8fd911e20dec47c4aa5a07e1a1411984710ac60d6c1a7905d19b6094419b867f20a22d6c0b083ab0b0212745524c63809640fc2f283670bd62e645dc8cc5170122561a283031129) (ReplayFast.packedGroup 6 0x391208dce570d620eac83382751de601048bf83d300a6445c66989591cea3a54722827f11e501860db821520ee395c3588b930082046c0468089016a02ec17b806111e5046e2b1909f079a085472b86b10c760c8c08d8c12883f45d440141b7a39a06dc8e7836887931a241b3d0fb15760dfc46c40b393e601040598367144623bc6b587e70f5e282c02083c31af228721b9c3c314e902ce26e80b286d3279443341b7a39a06dc3a1435989ba24520fbc1f7163d06de8e681b686571a7c68c84ad1ead0c0626e8918836f178c4f98301036e0cac1b58359023a416a195c32b00820dcc26885a68657239c020886703ee1a2c3f387af173601045b68bb518ae11da0fbc4d1170906de18085e3036e27cc20f88f1008207dc1b483c9008207dc1b4832a883f23c443341f789a2137448e88eb070a236a0dbc3010bc623fc02088e70d161f9c3e28627083e0e340db8a1d143243442e18ed704f624da0dbc041036e07dc2bf46278082219c1b5835316da2ed451188e71dae2e1448c81f90e7e2d8c192441f80820dce1478a1d06d335ac3f387c50cda17a486888ef11e642b41658ed70592097c20f4301860223c41b4432b870a3f5a180c30106e631ac08e8477060e35241f590c086030c041a984a507d6255a180c3730bc61a2426c866b0d8a0cac180431d8426015c19243018082409c18e86730d161f9c3f887670f8a1d2c3138b5f0602295c474906d1501189e56783771536140454945e3a39a178a2fec55303c5178e1b48353094a15861f0895686d30a3c479804106d212a652583c9940227aa1b4c9f720fe288a195c69f21490c06180837704be0da463e8aca84330c745af825f14ed07de339868b0fda1b5c3f387c51dae155c2f490d124420e1441941b7870a2a1a08dc22d023607da0bbc1cd0d4a03e48ff41078d4619948858106823745547cd4041836e046c0258041195a288c4ef837b13ed046e3a685a50082012c50d874d008205dc08d804b04320cac1f38109142628744c88a0b126e3bdc28187e70fca28543b387c51d9e288c2f490450a0e0f244ef432b82360104025832a8433012c020874d0b4a286c1ad804b02361d340208177065608642b182150c760f9c84f8e571e6e0f343588323182608b40fb88e71446096c34787e70fda1f1436b8a1d141624dc4fb85e918120b24313432b8d120f9c46c41b7809601044bc4177808206dc0f0404182ee1d342d5926102ee1d342d5832b02ee1d342d585a5173e19dc0bb874d0b56010493041ab835605fa020c1770e9a16ac020832b995a17f2020c5e302ee19cc3a685a50b56046c34787e5173e228c4da890f11422e8417d8ec91cc60104086832b07ce2dea195c763024e0cac0ed82ad105a1cc43658561095219122f1c5e302ee1d342d592608cef046c1f385c48bc71d340bb85ab06b606dc2f185fd959e0dfc5d34177823619dc0bb804b0d121aac2fe807d07ce29043dd837700e51eee1ae81c511c11aae3e9811b0cee05dc3cd81090a1619cc3478e631d921f9c08581f90ece395c35887d102f21aac3accb53172d1aae355850512c60bf453a46ab92da0bf45404677836e047c0bbc177195a0a3e4eb886282ef046c3e9817707ce142c084866906b61a2414783130a062ddc55d867706fe43ea33bc69f0d860dbc0e6892d1e3a49a42498ff305ba08c44be86a50f76094c0c287a88627241426a8b48851f046c0bb83130a163b240fc8e570d56398c08586a5051e02aa189c7d3137e0e144cb41778cee32b40bb8cd320460dfc5c841778e9a16943e9811b136e0bec02581c706b605dc085811506260fc43ac86a91d9e153c2838ba9208a2eba33bc7d30e9a16944db8ba91716334c48882fb114e19cc33b8ec91cc61a3c02087e70fca1d8c8f28b7d021a049c19581db055a20b439886cb0ac212a43f047d382360d6c31d8f370d57012c1b3c36706fe219a0bbc07d038e3e940bb8c7b21521ac435583f10aa6007490c4707981a168460c45e386e60d4c0e68b7112ae0b8c177802b0042178c7c887071e6a066a3a6c1b700961d0e50f8bb9070a2a2231dc661060a0c1c6ac909e851b0a3463a4607979e16845ea460586a60dac335820d05c6319c0f982928adb1b0c43d436786ce2b62285c217068d125687e8b808853012c51d85a1148505d60bb80f702e907860258a1f0b5628620dcc5771b9106de0f081b9077212540db85df0236012c173867908521e7431b850b0ada096c2f290570d1e1f9c3e288fb1462246c2d090ad182912560f0811b092a12343028fe0892b07840dc81b706ea177c08d835b05ce08348b187d3146506e60db81e106ea046c2ef82e7041a104c51941b783c20dd408d804b0d1210a40dc81b7092a01ec85b8a6f0f4906e617385df021208447d587e30c0e3b1c1dc841504a506de0f08429023619e417383750bbe012c34481b7077206e430381f90ada23ec3a189d10b42272a2b6d26523a22f920dcc1e105ce06dc31b835b22c61d320dbc1e1023619e4025848d0ada463c63f81b924ca415c0db868f09d61f9c0fc875b222a28fc31d879a837315b408d848d037207822b6c1e1023619e4025856d170e25e42d08acf169e0dfc5fb47438096298c4f387430fe21a3c339866f146d279e4948ffb13cd181e9168ec7052515b608d83e70236078433c848d06b6)))) (q (q (ReplayFast.packedGroup 6 0x1cf42528a2507c2002210cc00906a622f409b866b06d60c9432e86570cc20c1439e84a5144a0f84685824f0242078c75680410a39082e0f1860d0a5e082c0f182191d29093e0048353117a04dc335836b064a197432b8661060a1cf42528a2507c20b74171826f048601d4685863b0cc616e43e986a9004e04f40f191eb073a2c94127818909fd093e0f18c9f049e204451085010c1d093e7468e951cbe0e84732420b80821cd44ff89c11d7d04de1a9825900120d4c39e82dd094a260c1f087f682430d4c39e836b00120c9445e84a50242137208ed0570d19009e26e8009804e1974350800906d60d4c5b4831f0492059c903402786a600241a1836b0cd6009c39e832106061a1c11f832d067a01fc09b80b51452434a013c00906d6009c0e2811d0f6e0cca013c4a512ae0084004836b07460d5a004c35303be082c6b98027069a0022013c3530416004408c83430d0e0c841278025004e210c6dc424f84160d4c18183430d0e19ac127801112ae2dd42578da5031213fc5a5424f841646dc1058321049e02d405e84a10bea418a127c20b06060d0c34383530cd628a44ab420b86a6077c1a18353041619748508d0d0011082e2528353051a082c016836b06860c740e287ef07d61aac10a8f37188e093c8e18189121211bc7f483868d570d0c1a9828d094a0dac0e287ef03920b7479b80c108de470a18ec35302f612941a9828d04160d4c1a183eb05ba08543fb428d86a60dac146831d0c571b041cd45f58f9e1b3a18ec28d06a646441a983431a1a1364315428d85e21294146836b06a60c7c090811921420d0c33589570bea343426c8986851b129435583190cae0d4c1b582131a160c740e2828d033d1aae1788353141a195c1b584a52222342c18ec9f309b21cc418e86aa8b5b25fc2d6898c90870c0c8e44833867208ec0bd47f7917a09541828238863b0c7448047ef8a3245f409c400989b200223cec46509391b3e36786ab081a10042038e088c5712641e8862a8ee7175c31e46cf8d561b3c20183fb1c211b3e70684091d6518ae35589f287471b3c3ce43438c560d4c1a1836b00220c9418f8249060e1dcc1d1915d02821f060b88dc28ee70714367462b86a60d0c08e812102ce0d5e03f82ef02f50d0e1ab834306d60d4c18e883a868718ac36184cb068518ae478835509a60d0e31584990d562c744f9804b06863ab2355c7730d560ff41ff8e128d57383c2028ebc88fb2d0c585847d165518ae1cb83d10d820d541ab835309a6002431586ab05e2472c67a86368d57483c231868518a118ae360835506ae0d4c269800918620dac33581df13e61aac360891f08c618ac3e083a286ab07141aa46bd99de08a42e9468f8d7a1a3a3f1ce85029e39523f0c5db167d1f5669d907d018a38f2216c2290c1208c452d842d01811f4e00385ce8f770aec13745d18b9e174404785168f3b059c19247739d6e3ac42058e0a86ab0d541b5839c8ec7031c7b9474d9cda38dc13f8e788e8b43b45d9474386a63ab239fc28720a51cc623189e88e0730f43ea8a4f16591af659b86bc8d9711942a746ab8d561b2c20583fd1bfd1b2e70283ff1d4508965e88be70a2a303a0eac6c303a907be11281ee86af0d5c36846bd96722d1223cc47916e51ac624c8ea883df2f24600851503dd08965e0822503dd03a6074849e8a3b1cd428e46ab9d5638042028ea08d1f2ccc5a046778d0e04d44a346458fde2c6a313c69f0e891846337866d175d179e2f485e7208911fe2ef808d011211fc14b460587862ae22f3c507112a188a2f1c9a309a226ba2e4ca6909a229f22d3cb8109a22c6a2c9c50514e913364d784cd136515462a88b148aff3ae4566457994ea11f454045618bd243448228f470c4515660fc85c88a8325dc5b58bae8a1f254c56a8ad10a1e295a28ec60d1d5d13761ef912489af3cac31e44ad8bce357421f8622877f03141df44a98ac61dca23bc2b50c210a6606a8298884715bc5fa435f8d7a0d7a1e4c02b0fed0efe01f894c871706b48df4371806a210a1b3c1a70a390c8e0aa85928047069c011431781a6108a169c35b24cd0a660d392288523055438141ff83fe25d2105c20b130509de1df85590af107fe4ad84d712d904f65b1813d060e30aa0f9c8f509ba2ae2059c8e909aa29f2030c0610f6e02ca08dc29b05320b5c13b40b380c208341b8866b016618141a988c116d20b8c35481f313f2064c1d140b380c2046c0598c670cc6107c2b0411b81660f9c08d80b3062e0184106837106460b4c13c830d0b1601041e481ff052208b44b5431780c20b4c08d80b3041a0dc413c866b061a162c020868903e60c5c6a4838b06ce07fa1c5c317041a09044fc809f07c20e2a0dbcafd0331046e03082d302122a7c09e83bd01661a24473811b0f3a19e47d181e3036d046e0308109016608341b8811b0646015c522411b85a6239c3448109153e04f41de83710cd607cc18b8d4902361d3c1b381b6855b107443e87ec83ff3a3473a8eb703b60ab402281ff1e8620b2059c06102120b4c05941b78082397c746832911de1504254411b8cc2195c2ce82411202027c4fc4061836e1b1c0db82151cae1ac45c98563213e01846238f37094a015c4804061836e085472b86b117261a242b1909f0082018483382750236134c73a8e9511e609ec13f8e9d1eba) (ReplayFast.packedGroup 6 0x93c84690ee823703f40ba8f7501360dac08d824f19a60b642f083750656244c1ac8301207a0b04149839d17150b66669824f05b2071c2618bf10a0e1ffc5c8411b813605d47ba80fd00120dac1a985e106ea0d2c0e0865f0ad2159c21c811b219e027c485802e8697334c1ba8ef306562f8c88b809f10750cae21c922e85b3244c0f98359060241fc87c41759eea17744238396820f1b2c2a940fd8136002416c81750ac641e41a38e57245e1aa435183cd0d0a158c1b786690b76433c501911f01fa041c8498f211ab20cac5ec8235068105d67ba809b069205d4254873882eb3dd404d834903be002416c817508fa0b041b7900506d60d2c26e447d86920dbc12c822900ea160c86783f117d60f2407b8f4d0fa10d2e3088b9d049e1d7a08bc361022d0cd67a68334822f0f3c1e6911f022d05d616c8f7501360dac66b834b038a477403e89cd156e0b0426e886f02ea16ec35483f085b313cc23e83970966026c34484d909960b641a58243222512ce5e584b309bd05de79084bd02ed13ce1cb8f7508fa0b0404d836b0ea61372197c1cd06de0cba26ecceb0eb2434485f44b381d61e72256c3090ed512a67d18129245d11f6254822908fa12a61a4809a88fb096489c804d0b1105de0e68177157d10e609a84a882c30d2c0bd81611fb10b6626c84cb038a0d2c3da409b81360b644bc439d84b6074216cc09b1eea0da41b786c3039a0b641b58a1f144646c450e436da0ce415204dc36d06d6026c7ba83690d3e0e721efcb2f03a212b41ef439d93f619cc34687ed19d61d6485f86d70bd20e142bc862286db2d2c04dc2d9013619cc1b58369179611d46c79193058202aa04dc09b05b20dac7ba836906de1b0c0e684df0a4a32b4878839d0929026e334847d0bc20db47ba83690872026c6bf436d88fa0dd42f0866906da0da223ecf7506d2073436182d906d611f46c784b309830e145c844b386de2e448d88a8688fb0dac00482d90ce61a2c7ba836906de1b0c0e687e7096611f4697875b0e2a042c35280ab058203747b784751886149c53544b38d261d9c3ad8715021606640bc8a89070a2be460f825f131d11f625989b885b311f41b78368841723741ba820b0e3a0b641358292896726ec8d889be894346c44d3447d8bba19a461f865922b510be5ac838514e910b6026841507a50f7e13d896687bb027404f860902310d661ac8b1a86af2ed456c85411771045e33486f90ace045a1a9c6910fda1b5c3f387c506ae0d4c5b3439da3622aea1c3c6bf24490c061808b1e86db1b0c912436b9eea0102106c5d704190cf65b084b4860f14144b1406190ee0102004c30706a20024030822a860711bc3bb422b95ae2a2c1bd8bba844f02d403f421983de2c7210ac22b045e0482109c02f09e603dc264406180c208541ee42058d0a08cc44e41198ba2023428b8c8f005d01861838303067a19ac08c86850466400c030869d0ad619946b984c1199504661838009067a0dac1ce83a302320c0c50681f90432334c5c4900f1715046634e836b060e0c0c19e80090cd60e741d183dd040a084c1138571070e0f74109830700120dac1ce83a30d0e278408c836c87bb0c1c181833d14190e8e34483a1957602ce059837b21f50e766b98306870f200c4ab436d860619ac6108d19027645ba1b5c307067a012c75643578a1e2b4a1a9c24f211a25241a2c37b12ed0d0e51d85a5146d0cf61a28306866708c4769432d892a2eda192cc7904a50c8667a920f0c650c7e3fa81ee863b2f842a943198bee2e8a127c24f1f7a3efa183c00906d10c1605b80b90c290afe15b82f684eb2cf45a385a11669093e5dc8faf176908e61d983dd0e2107be0f78ba4841b17fc60141f5a4b22eda0f7c3c316ad07265b2847c826f04dc4ff413d8b3e24aa09bc7070b4a16ac6034131826e07ba008c86f11610026008800906a60714341412184de1f4a008c35303be0042013c4690ba900461b58353200a0d4c0988011004e04f4004836b063e195c6858307024208342528213224a085410283e103ea05ec11481c9049e09d43068239017e0afc11f8aeb0eed08e60f18239164a25e2127c24f08623e4488b41f5847609240f681e3164a2354756402786d60d4c098831f024200442528213004d04c61b58353200a04c41a68121060a078c18e804b06a6472c08c834d06320834102832103ea1472190c22f228507d613781f4863b04c4182834d03c61d0a0fac1f50ca61f4c3df823b04510c1608c800902620d6c1ef8cc0844f1ee4113428d8096421a0fac83302b60cea098c28d0242129410281f504260d4c5a584b3026206240bd424f8ae2093a146c121094a081460983df0011093e2e685d305761af210cd0cb201e498a105c42f0a5507d625281210ff2002417782dd07ba030209bc13703ea167c5de85ea83eb07d45f6850917ad04de09b859f06d904de0fa8bfa8243473c10c866b06a60dac19288bd0cba195c33083050e7a129409b8a25001201ec090825104520a4c7d1842d1d8d048610c866b06a60dac19288bd0cba195c33083050e7a129409b8a250012198c090825104160f8411c80bf02f614cc0c484fa84170d4c10c82510d2e002445e86571a16048439e813700ea129431d8305060e093c11c820b057a08a42e8424f86a619ac1b58325117a197432b8661060a)) (q (ReplayFast.packedGroup 6 0x183415e8ec70fa50c2e163817100a60224163841521ce04541e88b6124610bd602389dd1a0a151a117c3a7088a148485d8094842b11e44e441c98d12012c0b1836282c323b4304415986b6317a099c4e70a5d04860398753024200240998aff024a3b2c2668deb134104ce6758b87095a42fa090c2e3236501ce7d385d90aca1eb43a9834900e608541f8828d05ea0c2c099848502c101ce090828d14a201ca090c1210bb20db2090c1c906921eb40ac84a90bb215940908e4b236507262ec85650f5a0d2411784c7087212a409040738f5a17641f8834d0ea60d24146822f095201cc5ad8359051901ce03984d903910d6634384af0bb2159433483bb24620d62294c0f309e20e2a293cddf1c7d147633e865a8a2f143c1d44511842203f2287c1f901f914360209096844f006c1134505934e24a4539421b8d1a10743378b3c8413086c104802e83d7081c25a41058cca07ac08291ac8337067c0cd80f90f5114063b9911a89ff10446b3449382c60da2246c48d092513d6004879a89e713d435f84f289eb079c8a6826f016e02fc24d89f089e7079c1378cf1229a180c508433d911a0cf467744eb83fa00244ca44dd88aa10f43cf44d781ae283c7a244c38eaa3d3a25ecb3502ea2c3225dc4670c290bd61a482f483930724358428d8692077c1a4834d03c60a34756448f8caa123a251c50709450c26343830889671a742ec892c87b73cac24942f58bba0bd4178900502f6373c36082f100fa492c26b421590ee3dd452883cd16b5058610a833682b305640b0422f8bba40ac7ba8a51225646b443b416185e21b048f483db08ce2bec30b87a5045e492c0b090d882b31a14814823302b112b60258d6b19ba012c2f68625058246ca254d03f08e2317c11985630d0a19a4429882f24162d6c1d582290b01124e2eb83b70c65009e2b58609004e0302184c30b22e1080e1848202891f197c3318cca88f327542cf89ce860b25840fe89a6857f0c1415f41c983922ffc23c8b428407080c4e944858466400a23fc055043d10e61848510885f19b456e43798d3a10e2136c26d06950a5e0468089052d0bae34e8c1a830b176c1bc8609030a0baa1dcc3c31589058e00481628697441c1a5416382c60cbe0e686c306b60dbc2a78bcb08ca0cba0b1c16300820d6c1dc842f231e14341db43b982c601042d085af06b610bc36091dd0bae0bc462683a30ee6180c9318f2b077110be0b185ab19d50ee64af8a071fca2692197cc5f073d08e61f0823885f703dc85142eb8ae604620bbc36f06ba123a0b1c177217e05dc0b189790a0a10ba0b1c163142d05de0bb821d85c602aa0bbc17701560bbc16e80ed065e34bc10e8ed309e905de0bb84b3015505de242836f02ee177c17583b9231e179417d8a230ce62ed439b923485f717942ba836f08fe177c175841d0fda1cdc8d789b9143a486c920838505f613ac2ac8aa8890b15d41b7817708fe0bac360848509521dcc249918e8953143436082eb0bbe4482242c2eb015505de0bb899b0f3648cc183c30712d90dce919894882ef121464b817713e625e41c2866d150e0dcc67444858bae1b041788485189a18f4249c603092505de0bb89be89271294795448585e202ac36084a50a1a175c890447d8bae3ff221dc6df00d510e62b58a028857267c1f9d23312a50f7e2eb8d4c8687012c1a143a38bae328a1d0c23309750e76178920c83a7074c1ae807d11c109d634482750b5e10ea19ec5d90679046e35f811a86cb15bc25643598d3a2c220e1cd4903850d5e3b291fc86a706b44b2434b9172308a19ec0bf13310cae184893a85b30d7403e82e0843b34bc21580c083ff17a42de4177a46625da0bac3c3163d03b60bb832e80f3124c03c80ec826b0dbc912411b8922163a07ec0730212026e04d807320ee03f47ba811b20f208cc81f8c8708220afc129411b9eea026c039868520ee03f41199079207e05641f58c8707a60afc24241179c6623e2039c11b00e60dd407e8689022e1b140ba4117823604d47ba807310822b044c4407381fa046c039907106ca0dac30683530c221a346758759049e2e1c85f87e70fda14e43e286d707be39da039c135023603f404d836b03fe3dd41a98b4b217e045c039837b148107fe08d8135079e456c7ba90990cc2194c5a5866907920d8419e413581fa1a2408d83970d8a0dac7ba813506ea05d63138b4a826b0d4c34481ff0c8a3a5c127861118c1046e7ba80fd01360024344811b065604d41ba8175219e0e848af85e1079e48bc7cb865f0b8e14a42088c79146505d609a915f02ea3dd404d811b026a0dd468d81c706d60f3c10e8b610792276c20a8c270a0e0d6210ed22f026b0cac07e81751eea0dac09a83a319a6408c5c88b8b1b1e19b42f6875f05920dec4a4413581fa3dd40ba811b01360dac0e38135043a1a343f686d706ae141c613854f08ea1aa416c85870cbe159c7f684f91722363c35a862285b3309c0e383cf069610544ed82d886af087434687ed0dae0d5c12787fe8697071c1a54135838e334c09a83590a0e309c2a78f070d52208a1accb9117163eb46c7434ba3aa153a195c1751eea18341b5824f1d810b6632f841f16c107065b08582812f032c04b411b85b2046c19583f303810cae08d90dc85b303f40ba836b0236087434687ed0dae3dd41a985a721d6) (q (ReplayFast.packedGroup 6 0x2e454c8e3701c237f41af86e1115a02b60aa8e8480db01e474381891cc206b405b80b9153238dc04080e11bfa00cc0738e7d038a3a0c03c8e8708ae0d7c15187d4801b139c0e28e8300f23a1c213806d1c6e01e406e80ad001903760e28e8300f23a1c22b806d1c6e037473380e101ce39f415184c681bb01e474381c51d0601b471b80dd05320e3c73e80e3095237f206ec0791d0e069c0e28e830a7e115c1af80c30e421ca43d087190a3e1e6424086b50c3211047458c871d02172c154800c80f301e473f83571cce06940e28e830186037407180d91cfa38dc42c86ef0dfa0e3c0df85451d09037603c8e7f06ae399c0d2835f038a3a0c6fe8399007225548ca8e3701ba0e3c73e40799d0a0d846fe8079075603ea03cc1c51d0601e41ab8e67034a15141b08dfd01b238dc0718e7d04de233207dc0d91c6e000c32b8663016a354c6aa803d007639b472680fb05d101e61ab8e6700f2000c33086571aa635540a1814d17b239521b0c35706c2399a1abc0790006198432b8d531aaa03846fe8357016a02e405b8a8f1cfa2a6471b80e11bfa0d7c3c4826f800602dc0f4c279050209f47368e7903d209ba1cccdfd00f2000c33086571aa635541abc14317b21f8a06dc4cd1d0901e60e28e83096e01e473f80db06ae37f44f686dd0dc63e3437e84c51d0a39543d88e61225a06bc72683990913062473343998a8a3e4a1abc0db00f239fc0e28e83018603640708e371cce13147428e550a8a122437786fd0345036e06d80e11cce131419bce85029a395206dcdfd098a1f8a03cc4b700f202c405784c51d0a395419b83571bfa1f8c06d435786be038c070841102f6168a06dce890006195c331835f038a3a0c06180b9016e02d46a98dfd01b6399c54c8a8f1c6e39f401986210732375407a827904fa39841ab8e7881b737f40e28e830a8a036c6fe835f209901e605c80b7016a01b471b80791cce03845478e7d0546131c0d784ae899b05540c48e4c898f37f4019808106be030c83e4079836a0d846fe80e302f63a141b08dfd01c639f41c782a3034a01b471b835f038a3a0c2a28079029a12be2628e5480f302043b1887310ca01e44004361834a01b471b835f038a3a0c0198e850a8a0ab658380db8dc61bf47c9406d838a3a0c06c80dd01b637f473e8e67071e06940368e848007000c04bc0971c6d000e25f80b5017202dc2578e67151e39f41568dfd1d0a0d7c0e28e83000622b445586e704f20a0413e87191cda39e43e18aed1d16172c1b084551d01000e00182ad1bfa3a140a187e302aa28ac72644bf838a113474144af855a37f40198e8500060d7c0e28e830a8a2c1c0ab86df0dc63fdc37e87c91cc212fc73f84c7088212ba25fc2ad1bfa3a14019835f160e1b7c7fb8489838a216474142ad81b238dc0e28e83097e39fc2258e8501c2399c2a280e31cfa0d7c06188590de61c641568488897f038c73e800306be071474180b91aa635541d58411156a0fbc25f8e890b2e188431b8b1a898f030c04a44b39cc212be72e8e80800707147418e870006109e29d8e8486c30d7c0e28e8301863a244548621197d0ab63108e88812f037406c825680073a1c00180971d020ecc1b08e3701ba0ab21b0ce870006025c74083b306c237f407182ad9cfa0a9414f82ad1d150d860e28e8308ae0d8473e80e7084d0d861af83610f1e1b8445444279cce109c37186fd0953468c74244279cce00cc1af8426812f0714741845706be025c3c786e1054639f406e80e701c638dc7338dfd0066109e5838e84812f0d7c0e28e83018612042208e3701ba025c73e4003838a3a0c743845706be003471b80d901ba036c73e80971bfa399c0e28e8306be030c090805d0f1e1e2c37080230006019a1b0c35f038a025c741400d838a3a0c743845706be030c05c80b7016a003473380e1151e37f473e803300d21b9c38c8097969a3a22006c081038a3a0c743845706be02dc1b084b709521d54011805d000200346fe80e31cfa12bc7408441012e109c13c828104fa16e47368aed1cf112be02e8dfd00f61922254c35f038a3a0c06186dd0f16120422584411cfe3a043248e85082237f401989c686c33a1c0d38081038a3a0c22b835f01860d843b490b10f16139c240840788820c1a1b0c1b506be071402e8dfd00f61534441435f838a3a0c742834b880e3a22183cb6f1d010ab62368e788417103474441c581ca03ac12b412182ae3a1208fcda11d01026e65d8cb90d6501d6263807504f2048434480090f36047c02584b3095e48cc3f392610eb6276404d411f80121e6c0e28ceb169601d413c812102c625e4930809b040e085c0fc83a9008216c408f85d90696418c91583e70a6507160908b4b0d3e01d44fd926102c6012c91984f4830b0d242544121a10e0d344bc84af070a42fa03ac4c7060e0d7c004908700ea0dbc1a49005210e01d402584b30fce1d6c257879b125207e41a482e301fa4984110810b16960d8485f836f19d60ab43ac85db04161f8446e828d013e04840e28184855b08a4156407582c601d2263c57f095e0dec85f44b3a10e107485f40758a22498202dc07500b512be2c98a80895b16742388f9484db176c1ba829b0fb2027c136448583f20daa23ccb010d6d0cfe88f833e88731aa41ba809d1a22262a1f8c66909650db6066882886b3) (ReplayFast.packedGroup 6 0x29e742809788023a22027c039160d00ce7428d551aa601d40198e370002013c7c88edf001a025c73f80a71d06064c733818f1cc2068429b80d5037a1ca438c872107f603d40748b6f090210f474040f5801a025c73f80a71d0600cc71b81931cce063c73081a100ea14dc06a81bd0e4a1b844f68dfd0e463dfc2739201027503a622c84551d163a0444f8fe91cf216e447b40a7812e39fc0198e370326399c0c78e61034201d429b800d014e37f406681bd0e4a1b8481c8e88814f00cc71b804f00ea00046a98d5508c6104c7c88edf0939025e0198e37009e000409e80331c6e064c027808900ea00041d580971bfa10442a9854d00fe1aa455a811516221f3a04bc0331c6e064c733818f1cc2068403a8537001a3a0c06a81bd0e4a1b8482680971d0500ce03a853701ea39fc0538dfd0066399c0a48e83012e031400688ad01d21b8c74386fd1651052607a8e7f00ae000409ec40f08c61e141cb849c8067029c6fe803301ea39fc03a800d0312398409e8e5502b612dc53c81491d06030c20381388187030c7414149838e031402e8537001a15247728e871d020d4c278829d1012118c57e413d801a06a409e85491d0e3a1452a870b1efe480427384f11dca3a0209ecdfd0a6e3a0c74481a900660314006840b027222b422086dd0dce3a0405087192402139c38f84b108a63a2c30d8486814f03d40538e7e8277000c72a40a78822029a08fce8b054a39f207ac0f5019603140638e831bfa3ec473340f59d0a03d472a811f0276398403a8537001a100c1df88ad1d021b8c37e87c91cce056c53c8b6e8277000c6fe411f8312399c01f80750a6e003408f80950dde1bf40d281bc823f112c2228e83027a3a0207ac03f00ea14dc006813b09723a1c07a81891cce068c3918ff7012a111408f40f59cc203d40d4803f089e025437480a102fe139c5b784ef1d0104ee01f800d02761bbc42c80951d0611147408b6f09ce04f473081a9030104f67f4846300ea00046a98da1031206447438e670842165400e849c827701d429b800d1e261bf43d881a30912398209cc8ad018a252a091c07d03c5048614e80c081d3035400688ad0dbe1b8c7fb86fd198e1f24259400381ee01240ae800281b712dc25c83ef08de3a1a056c53b1d0e11bc296406d80da248c492406d8b4204f200ec4131bf900360008143001a399c00e8dfd1d0a1f8c0aa8e4d0a32036c03681d7069a1362036c009001a399c0368e83003a37f43f18e8502aa39340ad814301ee062453c85491d0e39840568e37006603147e98be31cfe08bc2cd8e8081b701b4741800d1cce03a42a48e870a6e048473e801d1bfa1f8c74281551c9a056c25b8519015a38dc062805d20b20a8c06d40e98002050c0068e6700da3a0c09080e90922075c6e7862a82430034733806d1d06050c0008d531aaa0484248862f0c623b740eb412180da3a0c0008121091641ec0368e83001a399c2a48e870a6e00746fe87e31d0a0554726815b096e14640568e37018a017482c82a901b7036c27d8b6f1cc20d4c7404121801a399c0368e8301d3118c07440fb84f209f41408e7909e639b200ec00d1cce01b474180fb1d0a050c00081211c9a052472a8123044e01fc00e802102723ba42318afd08ee4362091c06d08263a0a090c06d1d06050c09040fb80da3a0c0a180fb1c9a0486209889281f701b47418143021600347338e85029239540008dcf114a02b40ce9137069a104c26c40ad801a399c0c98e4d015a01b474181430826370a036c06d0112003473381431aa6355407d80471d0a3a240c98e4d029239540c58e6101e60484452869b024604fc09d848f009600ac5c18167132611bc1bc913b0a69059e74384fb171e14545dd41238a6e398425b84c518ca3a1c22b838b09e20c1a090c06d001a399c000814301f6370c0c98e4d1d0a052472a818b1cc2020c7448089039a1b440f183e3098a030462f8e87053a39f422b81ad0a76188444d84d681f701b40068e67015a064c726406d81f639540368e7f001a399c74287e3029237f4726841102cd03ee07d800d1cce04840ad8e4d015a050c0068e67027600a409f91ef02b609247428351033a0dd43d3874d238104860368e7f0286000409081391ee200747268e8502aa402c6fe412186b601b473f81211c9a0eac19f8e85009a05546fe40ad815a37f2090c06d1cfe0c240a18d5506b604841d783b10fd62f8a090c057067d03ee0368e7f04ae00040a1841121b103765ce8bb6818737f404bc4091d0901b6036807987fa3a22036ce3700f237f411b806d0dbd01e674480791c6e092404b8e6c8153116422b8e8b22f23a1a04bc577089600fc42c86ed0efa0f2a03cce891c6e112c0658e7d0c42025c73080a900f2120a054c45508ae3a0404ccda11d0d025e310844b0196000403c82a70152120c7408e8b08ae3a1c15782bb02fa39e203cc78d00db3fdc42c400d801a0cda011c44b0af500360068e4d02a63a12006c1211bfa050c07b80090f51000e00481228003025c03c8e870006399c0e28e830a7e115c1af80c3010212fc240878d0f161e447fb86fd05320254000803d0066008c7368dfd049239f416180988007000c05c80b71532039c71b8e7d03d201b437680b701722a6471b80e11bfa00340e28e83148e1e0473f871f1d0101b60368e4d016e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f615881a51d0a017c7408087006639340be8dfd00ba00d4066817f9e822c1a0bec0471cfe3a1c0da8033014d05761ba81dd0a8e126a053c41110e21f02023c2b1034a3a1402f8e81010e043c6fe80470016029c09c843d1d060516209887e8273017c74083a700663934021800d078a1dfc16d81128223111443c40479d0a025c02f8e81010e3a140d282b1021e37f41de811101aa031c0698e831c6e39f402389dd1d12104c1248e6d0b12221a099c05f1d020e9c0198e4d154e15dc4838e6c8223017c7408087034a0ac40878dfd074e00cc7268043001a3f245798aaf0e0a1df47f18721078a111471b804713c609e40b38cb71cfa004c67b85851cf1043e02e8403019a3d04027410581e6398207dcdfd058e030e8d381708047008c74440a99d0a00cc1fc83fb1b8639fc051c87102e102866b081331e9d02661ad80010c42186c73e8f0b1d1501c676f89e280cb3a0c6fe80d100ba00040d78257015241ec6b18e7880bf017c71b8065008e01c409c8e7e80e30ecc23480711cc2026474381ad00663934079800d196e2cc4380406581323a1c02f8e370832019408880c2813311ac0198e4d00e23984079805f1c6e3a140068001013239fc0508f9113c600846fe8cb7064610cc38080a309ce2172061c0fb1d05028604c8e7f08d600cc72680711cc203cc0068cb70e0202840618fd509ce06aa061c5b91cc20004157826b11ee39e204cc05f020a38da038c099021e3a0c02f8e371d0a10640198e4d001a14ec088818b1cce069c1d980d5037a1c947cf88991caa03fc038808f000203040618434822337f40688064821f00047d08b6f00be38dc6d08e8708c2023c20c818b220e399c0d383b3086a030c6fe80cd00c9030e2dc829d008e278c017827904d607642b98e7904ca440c0c7405f8066393401d805f1cce031c0ae8e87018639840878e55028a14dc7a4410f89ee3d32061c05f1cce00cc72680151d0a03cc0d0817f0e0a17bc0be8e7f0e463b947bf87f280bf106408781111d0e37f4742805f1cc200542a48f4880bf0ecc06280331c9a0c8c02f80c31cfd057620c8111021f00046a980150826043a088cdfd018a0192087c3b308d219245b7849d093637a40c6838681f703ec73380011aa6355408784131bfa033c5178e7c821f0ecc234810f09361afc6f4819481f70ecc23480cd018e37f471b84131dd23fa40878f15113901960328e8080e311a4740406580ca37f47428e83081200cc726800d006a019c37387190a76115c09d8e8880cb00cc7268dfd006a0034000846100ca126c1fc80670dba1d842308001093e3fa42dc8619011e0004060829d0c063a2c22f86b50bf1019629b84610a0e3a1404780331c9a37f401a800d0002019436e86e31f1a1bfc44c8e5500e239fc20184e109ca12dc7f48b6f076647ac744856b009631ec304815c80e311841d6904700e212446f4884d0aca0f42038c001081e01c2048c40d1d09018e04880631d11024673682811cfa02443a680150066000407d81110c5e0954026913907a1044615982790d4a0bda07dc1810029018e0198e4d0076008c7368e8b00c639f400a8091022203ec0c0c41504a903ee3a68499056609e46a98d5501f504460198e4d0076008c7368e8b00c639f400a800d1aa635543c48dfd082a060417382df02220aac07d8e788303005400687891bfa105424c4111802a00343c48dfd0012105473680331c9a00ec6a98d5505e20b9c16f80fb1cf204442ba8f750e5a411c691411192a2354c6aa895d060a247c1bd8c1681f709cc7ba891f07aa1e9a031c281054a18743c94023802a00cc726803b004637f420a82491cfa018c74582a50c3a1e4c07d8b1a80c7005423380231bfa0924163841506b6000424d801508ce39f400080c10a6e0aec73c827d062e071c733402386b600540198e4d0076003403188ad0f121b7c13c8f63205e39f40118e6101e604441868437025a0602011ce7d00b2008c3c281818afa103c1d5846322a63bba011c00108ce0adc5714015802a3a0c0198e4d0076003401180c3035206046fe41a9802a008c026813988223172011c015001a00cc726803b1d063a14740844100462af46fe4023881204e200ace831cfe01e47418e7f001a00cc72688590dda1c140658cb7002a008a02fc00d115a2dbc02f84e7035239820c0c44d027104160008053075a0f640478a39030204142f09107041207020c0c0011472014c1d683d91f4e420a082cfa717bd030e06181bf1d0a37f40c0834b1d05030e1fc81c507f20eb42348f150f8e00046a98d551fd22b7c2b5810501863a0c038907707a1030e23a83f91ca6030a0e2c8e50c9106fe1fc864900023a142048e831dca13dc53c911c835300cc72680f30dba02840d54191806639348c5870b1fee111c78b417d80663934079800d1d0a05f465b8dfd030239fa0bfc0331c9a03cc0d0871b02fe139c5b7418f801a0adc0b38e7c83030eb4216417d806639340d085f31d0605f406691a306463a1c8d38e7e82fb06840198e4d01e639540be8dfd019a0dc4191871b1cfe05fc2738ee482fb06d401981711caa3934079800d058e39fc65b87011f1a1ec425b8c9282cf034c384415d94f213ec1fb86550b39052622083d300a638da09dc35b0002121c5a6861b1cfa1b2474540f593da41cc26e40e99cfe) (ReplayFast.packedGroup 6 0x264743401580020fe40198e4d003a37f401a800d087600cc726800d003a37f402f8e81074e000401a83f90016399c37d8f63078a111471b818b020a32da000c01d1bfa00ac73f8043005639fc0058e6700be3a04006800111fa00540e3843d109e3a0a00ac00d006600ac7268e7f003a017c74080231d0e0e9c6fe80350016399c1e287790e2e1d543738521115a00547304023804600ac73f801d1bfa00cc00684c502e600c474240238016399c0238e83009a008c74385491f1d013601580e88087100c74240238066393400e8dfd006a00340358b0f00be3a0422d8023005639fc1d3800b1cce003436e8755084a139c28a8703038e240a011c0471d06010c1f78021005639fc02f8e810002354c6aa8445004638da023c05f1d0200ac73f801d1bfa00341ff89ed01ea1b7436f85370eaa02847a78a4f1d0d010e0158e7f003a37f402f8e81001a118c2378e831d0e0ffc4f680f5161e1b7428484c2805700cc726801d1bfa00d402f8e81001a0eac01584b723f60fbc741845308de03447438e85081214ec03386e70e320524240402b803a37f40008d531aaa3a240158e83008639540238e37012200cc726801d1bfa003445686dd1f1a44b2023c0530045010e77791fb08c63a241ad83ab0066393400e8dfd006a017c7408087001a0004438809101823a1c8eb829d08b606cc021812d1cfa033c82140439d0e3a2c8a986b50ac604a45a38493166900ae74480331c9a00746fe803500be3a04006845501a2102c03386e70e3200ac72a88710276109c743402b801a00746fe8e89081600cc726803501a2019c36e8f8d0dc211d41ad800b1cce37ec0d88e8708de019200ecabd1d0a0074741805f1d0200cc726800d1cfe010c1d383fb087a0f143c387790efe139c3aa86ff110216e4744804109ca138c29b84b701590076209893d0826002c7338001003a071c427401d9cfe104c02f8e81001a370c71b8445120900560c58e368017007400a8e37001639fc029802b1075002e00e800b1d0614fc02f8e8108b6069c006843d00f2035424088350f2100ae005801d1d0614fc06a805f1d02116c0198e4d07f200ac73f8043074e10f4240878f0efa0f12015c3f9003a002c741853f034e00cc72684111d0a00ac6fe402388c6008c793884e804707747f9401d9d0a008c73f805f1d0200cc726800b009a398400e808708b6069c023810f1bfa025c03184e71e99007602f8e81010e008c73f800b08b6069c023810f0039018e02f8e81010e008c73f800b08b6069c0238e85021e37f42098e850066393402f8e810016008c73f804d1cc2021c22d81a7008e043c6fe83a70002354c6aa809700e20d9c3d18d61084a118c222806280e3141c02f8d531aaa12dc63d846310ae0fd41da8c8d09f22ba2031c84f093a01c471b404d81e613c42f78f0d2349011e14e800107d100c620188fc8047011c72a80331c9a00c48c58f9f0e4a003402680a5034614dc01183f900be3a0400081911c6e439c24c849b05ce119c08f404d8016011c72a803100663934078805f1d02116c0d381b5010e003464d80c7019a38dc1858dfc808f011c6fe804d1cc2022c742805d00be3a04005845b034e021c00680010a7a118c090836c809b37f40198e4d00be3a044fe800a808f017c740800b08b600cc7268e850a7a00c402385291cc1011e026802307f2022c07f83ab20ce00ba018c4b723f5008e742800b034e00cc726800d0a7a00ac6fe8023037a031c0188e3680471c8c7fb80230066393400581a70a7a00ac6fe8031a1ce1e5c044825108c631e2011c1b5006638dc0cb808b004600cc72682951cda018c78d812d1cf900ae01a82ac801706d402f8e81006639347438e85001611547418047005637f401a8b070dba3e340188e7f081e21c41d58e5501b6462a018c1b51d0e017c740800b08aa3a0c22e8e8b008e3a140198e4d005637f401a8b070dc61bf436f86fb015e114c00083a7078a111471b8089031e0302015c1b51d0e017c740800b08aa3a0c0238033082600c473f8097098a224442b86eb00563a2458e804b0281025e0198e4d036a017c740800d1caa05c40788dc3022238da023ce8500660fe41058dfd0062025c73f403181460b1a005ce851d0e06d4005820b1bfa00c47418015015238da018ce850016082c6fe83f91d0e06d40198031018639fa018ce85012e002e0238e8b034a3a14743805f1d02021c0198e4d0002002c6fe8035019a029c0be400b808e3a2c743800101a6002c01880a794ba0aa2005ce87036a017c74080330016051474180151c6e029c73f843d0271034e74384731aa6355406a80c701a63a0c71b8e7d0c5a0bd46814031808e3a2c74281a500be3a040438af31fee1da439080311c6e3f243be800d1052059c42885371cfa3a0c39984151d1204cc73f4031834a00cc726800d002a0a540b381bb04f239f41c68030808f06947428e87036a017c74080870066393415880471cfe04f471b803b018e00540ae80fb02fb01740bf415d8066393409e8e37018e011c73f82b1034a3a14743805f1d02021c1fc815d1bfa01747e4837110e239520aec3f9027a38dc00a8033008e39fc74381b50187000402680c300fd04f60238e7f1d0a3a1c0da80011aa635540be83f9027a37f40548e8308ca0574873413d80a60004204813d1d05)) (q (ReplayFast.packedGroup 6 0x2b409380610102010402680b31f8e20da026c0ad01020104026812710d6058c0828089118d0206026886b024e02b404180850102058c044886103e202da040c08100c2049c43580ad0166231420e8f250746229c2d48b1505b211f440584db117d013603080ad10d6021c0b188c510d60204030804d0012047c3fe8087015a058c45d8127083a01042eb83a3114e16a458a8c4d08fa17946f788be810f021c059c0ad024e022403088c4810f07e443580ad024e02041ce811a810302cc056812710d6018446181630112233a030c0b300c202b40938081083a233a040c009104a02b4025836b107a07e410880ff1035018643580ad0db20204020806107463bba040c86b0db202b4288811723d2021c04080851fba38e43ca8e42816702b443581270166034c0b180c7114503fe040808501fd031e43580ad024e02cc06981630d1a16c42d288a7001220840208081010a3dd40fc81090222022c06388148223049c05680b30d1a169445383e7009a044445b8503111104460598127015a034c4358ecd100a074c03a40b3815a19b4459404d82220024026881d103e0e14413404d815a21ac0888163009a049c0568083010a04a445390570d1a169446180b310bd04a605681290cda04cc42a8385106d04ce05680830102021408480fd03f207c44158813018f031c3a48284825302b40418085118a02cc430411b9fd6229a026c0ad024e046c044886b0d820d24178804d02ee203208dc86b025202b443581630236049c58a88370ce604cc02085a90bae328c453411b90d604d403a811b094e0a3209ac12710d602b40b18129106e19cc099804108fa0e8c45f82d91dc2202a099c68d015904a636086690bba04d2093c7e70243002408fc76710963e0c410411781fa02b2088c86b021f1d4c03a40b3816603f2082cd330eea2b9a07fc5131ff502de0048826816707e40f840ad915e01d405686bb10d6212c1bb8d7d106102b663688ae811f00244cf4077995e328430f8cbc809b0bc403b86c1028608a431e80e5009a104c86c404d809a01de03b82f10d8219fc2528229189a0e9431e4077811e0b8492582f1200a05ec1ad89ad22f601da047c08f05e21b0420982290c79023e17886c10286023c67680b701720394280408f85e20134128408d811a023c05d80bd1089006e3d6801a814f329465386b2809b091402640a588e21c3a026c1df00e9009603a8041014a10743f28ecf0fda1b5c3f387af009a00940e380ad03f2029c5bf8b7b1692179c6b78b8118722c3a056c0750082029420e87e51d9e1fb436b87e70eb61ebc0268025015a35cc0598d330bce15448808ba2815b01041b4849314321b0c1aa83a91369029e0128075014e32b41b440a780ea0104052841d0fca3b3c3f686d7004a35cc05385e3137244042f389ba814f134403a8041014a10743f6873b004a1a240568105014e043c07f8b1a821f013403a8025038e010461c8551162e48cc20d90ee820b1d148808bb0815b01d402080a5083a1f9476787ed0dae013401286890c32179c5d08745015a093c5d4855502090296026802500ea01045d381f7170a124c880867117722ed45ac868d0aae1f9c7da80a503f202b45d7404d804a010436380fd03f201345c286711ffe4452026c0fd03f201d401286c70086010420e87e70eb602cc02689bb12522a22059c9b912522a1a026c075008210743f28ecf0fda1b5c2f3802580ea010434490f106262aec33680250b8a010c24a85e9009a02ca012c07500822aec20e87ed0dae1f9c3e2866d0d12134c8788557004a0ef4221844903fe436c19685e50922406420b824d1d5504163389011011103fe0568baa81f703fc2d580fb085103fe07f8343024e2f3207fc5a10b4a0d0c07dc1270c0d03d60fa925d22ed01b60368927124216ac5d640f3801226da074c37505d5036e004836281ab1904069c04b0d19031e3ae82671ff6121434640c38a6e01d2057c5b90a1902b61a783a0809f100c02740a98bb60f72053c675200d02962cf8aa2814722e408b40a1929e2e9204cc5710471022e5028b1506a201d458e804b072e2c6c18685110116028481f80fd0bca07e4051808922121fb436b809881472b0c4b085050cf64232050c04b072e2c6c050821a811714440258b1b06de1b0c1f883491a5e022c0c2868f231902863f387ed0eb61b5c04b8099809629cc52989450592423403285e5207e29b204bc50f12510246287910881172c6c4428a7312c22d040c2825f03a22cf2044c04b083901e634687e70fda1d1c36b80719d8a060c846406b86921c4a032c5ed0b4a40f2031cb5b01f9017e0259176806700cc49f40538752234a026cbcb09be11d42514047a29e160a021c3971872177435f80430a920d6c37b400d864e3aac7028ead1c7e3a4400084090019010e35f854b09220e5a019c4eb147900c60d98388805b370c0cd4025808233a200dc025011a006c047821f0bb6174a015c02d0042087a011c4ed042900760678c83006e1f2a00ac1e31bc100363f488a8801702dc15b83c08003002c7338023002a39fc000840f1d06017c74084411c6e003400e8dfd07f200cc726803501a2019c36f8f630316398407981128047003400e8dfd00020fe40198e4d006a005473f840f1d06034403386e70e32017c74084551d123a1424084830a76) (q (ReplayFast.packedGroup 6 0x1fb436b87e70f8a1ebc0208b191af22c148de8443163628245584071962a124c06987e70f5e01045a084bd1af1011e58e803100ea011c2ba80410a2e022a023c0091372010c58d8041008e1b0c1b781cd0941011e0048511125e26e40218b1b133a0b2405789a6806301d44f98753163e00c4534837b008d00c658e80090202040c0188397163500c606987ed0dae1f9c3a3804b006203f40fc807100e5040e08083270aea022c58e80090a2224ba039c0731339040603a83f106d103260648281059d035668d90ce8147014423f8004811f034c08e404d81462b440448109008f01d45678ac506d2035456b80d30fda1b5c3f387c50096011c56a804d159219c4004808f15a646f456c408f95b2267c0448375008e2b541b480d515ae034c3f686d70fce1d9c3ad804b01462b4443690211596295c884822103f2042c097825b04d62be40bc84fd036d01365678009008e2b54562836901aa2b5c06987e51d9e1fb436b87e70ee21d9c3ad87af0096022413c80a315a221a44cf90230cee29e452483e715b2295c47a81f302f2106455c860522120884086804d15f2203c23d82770d9a1142044c36906a20224567804715aa254c56b8bbf011d02261b480d515ae034c3f3875b14ae002404480fc81ab0d441b440a386d2035405140a181ae115c05040d594ae0da456c804b01aa2b3c0048091133d035656c8369008e2b5404b80a386a22b5a04bc59f0aaa4024069408993b2267a023c075011219e455c809715ae010c567804715a20ee46c440978cce125c044c04301122b5c35c836881130024567804715a2168421540478012194456b807500862b3c4cf8047041a0da402080d50fce0c3c33c8952808f194456b807500862b3c55c85af133e0fcc3288ad700ea010c56785af0d7e0b9c1ef8ad915a60ee4911400d801a028c06987e70eb6011c04b85c8808f011c05180d30fce1d6c07e81f9125229d2023c0a301a61f9c3ad80fd03f224a400680750622010c5348a890c821dec5f9400d8212158c08185d9008e1a1427f80d30fce1d6c07e81f901460c4417c89c510ee1eb418a800d0cd2012c03a85370202140c103834f096a2ddc0444101820601d429b85630bb2011c34284ff138a21dc3d680d30fce1d6c07e81f901460c4417c8315001a19a40258207069e12d4189808981120402081c0a301a61f9c3ad80fd03f20c540068575009600947f4850b049601d429b810107f23aec7098eb7082e377c7f98e4482030fe48fd8ebb1c263af401a843f1b8903fe33682c900f2425c4dc40a380ea00244df8043021203f42b186690d0a26c405185d90f5a0cf42188047223e07aa051c0d3008603f44d889bb0fda1b5c0258025137241a476884750a0e3df41e485630b02011c10380a281a7012c20e80ff158e034a018c03101f903fe069866f009610745d7804b083a03fc0258691083a1a241f3905e81ff2e440258691083a19dc1f3830081ab012c34880d30cde19c420e80d5004a08145eb40d581fe035403a804b0d22107410683010cee2dbc42d40ff8096107403a8cd317210356069866f009610745d74095950600ee1b989968063012c0fc80d50e921f5c03887ad0c3209e4018825b05060a1416282cb01fe00ec5ad8101067900ee03981f900962944217868d0fce1d6c18883150c860bfc01d809481ff01cc10b82070bb207e406a87d70096188c2f2903f01fe046481140ff81aa1f5c0258a51085e1a343f3875b1252297c81d8a66812b012c0398a51085e1a343f6873b040e0c9c30f844d012a1bb43749025044616443dd903f15ee21d407f87fe8063012c0fc80d50e921f5c03880730f5a0c9c8cf888d0bca189431182c5059604045ad8a51085e1a343f3875b06220c5417f8031050a113401d80950dda40941118e91047a39ea018c1f9009603543a487d700e222348cf85e5020218941628030820317641dd403180e61eb42dc81f900960c9c5ad8a51085e1a343f3875b12520c4417f82690e821db453380310ffd03563ae826701aa0c42026c04d0ac103fe0268100818f013483e40b7809a2062050c04d04b902160268f44803702146d5400d8ac619a4342835b003600342c086a3046620bc1f08b5a801b1a1400d84110d2a0f34006835b079e447c644804b0ac619a437580b716b5006e006804b06b6158c334868522b6028483c8e57068e3dd41e686a31406104405b8d59046a12b41b2400da07e36cc2b186690d0a0f842cc882f001a17643d68b10801b36cc34285630cd240fc2cc882f07c2006c7f48ea7018e3aac07f841104aa19fc483873f001903fe2b1858120f23a8c3548b5b087a147444740c787f2158c2ba8413081e381483c86811d463f7429340b78206442c0f68173122d006e00d83e7016d006e2b180fd1b6619a434283e107ce1664417800916b63ab400d8024816f158c07e86850b3a108c11f80b71d5a19a401284170bb21eb45fe83cf065612d45b740b7881e3ab443b80248167392c39a40ad93460f0c4d440a18a3a1aa472b409f801226aa02dc09f00b5022638f8876810f021c13f82811ad9021e696827d1a61021600c8ca481071a9c357839f0fb902063de831b0ff5018603680dd24ca41bc050404d815a04843f3804d011222ca026c06110c201341bb883e80c301841bd804c80c301341bf882a809b) (ReplayFast.packedGroup 6 0x86462440b38cd200041e8803101630234056c40d231102366de8073880a3782038c039006e34e201ec40507fa313a019cc59049a36c2013c3d11b750056326841e80030d6c000400b824a2e92000c08d004e0004126800b002e00cc619801523de00f200ac001049a00cc0138c33011a002c00b9217002a00f6616814d18a500ce04680270002002c00b8033007a0054661814f1a3d00f63578c910332051c8f78cc28067023401380010016005c357814b02a200cc0cc91ef191500ce04680270002002c0ab814b002e337c00ac6af0cd647bc17d400b849a005c00580711a4a316400a8537006e20e47618ce5034247bc680400b8cce245c12086690c96191c356804b00821f7417882ef00da05842ce40018cce02346d88027002e002c039803d01c6090c00080ad175a02c401940ad802e02340138db1001601cc01e86690c961a9c356804b008204fc7258cd51b0a02b407d4073811a19a43538667122e01b402082df05e60f6a005c0270cce02346898db107f2005c0058c45007a033448b904b00961b8c09f86fd19aa030c0d1400b80160f946c2403d9a261abc35386ad188a00f40a88bdd014d009e07380271b6201cc020803307ca039c013808d0cce36c403980410066114c05f83f9175a02c4000823b048634d462288b505e23cac0eb8da70a6e23240689073017902c62c684711b6900ce62f90df006501ce32586ad1c96199c0138db101ce19a435380c1015a271407a402781ce023432586a70cce1ab41ca80db0d3201cc725802680e701cc00583e515f901ce33380b9175a02341208537072a036c193824d048e0fe405980c501d6032c0588c3b0b1a01cc62d89811de9032e695858d0196351a058c0d111921b743738f810e3202c2075cd5b0b1a376c065c2b704c503163348667091612440968c79018a04da058c0bd08a602c422c89811dea3bfc6b440bd890e186445a40b387f201c462c80b3006e18644c082df1e56114c6eb80d1025502e600b80250c961ab47258017011a199c1ca80db0096005407386a7004f2bf4056802705ed00563338014815b02e4246408d802e01f404680ad00e9009601280411bc102b605c80bf091624d41818ae0811b0234323864f00ea48fc86f905d06d1023662f82dd011a3b4c2b6408d86ba36c4178801707ca19a432691eb08de13e40988dac807b02b466a4017807a005c1f6815881170ff46d1400b8c96191c005403d86d2005c3258647007a02ec005c0bf001500f601e80170c9e1abc335823307da3c3c8678980807b005c32786af0cd600f407382331e1e433c1f680c0807b005c1f3803d0e5e01d201ec0eb111602f424e40338c8e193c333833911bd005e00b8033011a0b741ad808a8067023401e86690d5e1a9c33386ad0cd636c41ca8d2505c60d240388241049a0d740198d6518b2245c194815119ca026c07b9137214502ce333860d0e6a37b2056cc450296344a046c075007a005c1ad86690cce02340078137015a02cc06582bf0189032e17282d71b2d031633586690cce008c007864b0c8e193c3568985018a392c15a83390be2091c6a381fd128503163538ef924d102ce01e801706b6192c33386ad01b60f8c2af8ef51c9617c46da40ad8cce00f400b8669011a04dc007880713dd023625b86af0d4e1ab46d88071048235940ed808d0286378400c809b05da057c672408d9b62093462c8247048200f400b835b0c96199c3568917011a37841f181571dea0c946928ded01663be2046c03d096e1abc35386ad011a026c047c0191bc1023633486670cd60f5c10c8dbe807b005c01e8bab002e0d6c046803d015a023c3f686d70fce1d9c32586ad1c961f4c08082c11f8618a422c80c51aca096c3358baf136e37ac4b78289050e32146a18a850196076c57c83851469040601e8669173d02b632586ad1c96005c045c6690cce02b4007403d807a169400b925a807b00f43258017011a1ab472587d30116227c6f68669020217b45d141018cd22e9a062c2411b61022e00b864b0d5a023438884710b9900f63258017011a1ab472585a1007a37b42388614807b16842aa864b002e02343568e4b0fa60d6c2f285cd1fd61f9c3d7808b007a17b45ac403d9fd61f9c2d08db10cd626ec187803d12e5022e904808a815b157c03a403d85120a1c6428d43007a16841268c59018a1f1c1fc894b00d1023600b80410c1a093c6f6408b80ea157c018401786b60bcc16f888b002d01ce2388c5a80e3350c1238db0808f375c62c80310fbe0ffc6df402785ce176c046864b1c96011c013808b00e20b94119807280e3193c32585db1c96191c357866b068203dc85182e500e1022e04683270c96392c33486470c9e1a9c333819303962bf40c48453138a1f4c678807306822f740018cf3001e31646a18d65190a3404062910e80e719a4323864f0d4e199c120833b1b622f74679800e804f011c17385db011a192c72586690d5e199c01381cb15fa27143e98289033a01c4120805f1b6101c6323864f06820cd438e91ee804f0b9c2ed808d0c96392c357819f13160a2401387d2808f0b9c2ed808d038e191c32786a7069e0ce4083831c806301d44f990e5163a00c40048041008e2c5424980d30fce1ebc03889b9015a35e2038cb1d0062011c58a8071008218fc919895b0cda07e458a849301a6)))) (q (q (ReplayFast.packedGroup 6 0x94c45a835b0cd2199c1f382311da6002a00ec0130002094c00e803f07f2004c0228025019e004403486e50e1a0d6c334864b0d4e199c356804f0b1616641f380510c3a351c6e085770b6a002c02085c50b9e0ae40e3926880a30f9c2c583f906b616dc1998eca809f22d4008402b8c961ab4025804106b2299200ec03f07f2004c0228025019e004403486e50e1a1b4c69f8dbd0aee013c6e3802b00a2014c30e8de30e9e2cec2dc801d1af5014e3348667181608040258ec71af501461fc858b0b3216cc30e8de2809f004c69f8011008a36f42bb803f07f2009406780690dbe1bec1d38443078d0116207803f8022004c00086670cd2094c00780310c961abc35684630b32127406f829b007e1a5c2e7403f8d5a0004357829b0cd2199c02086f1005e16b2019cc370aee3122017c001010e31cc634827b18dd00ae009802e802f0f446de4011802e004c000866718b2366c6a18de1006e00841fc8d5707ce00fc0088253005608c42cc8d2514f600ca01fcd43006e00046cd80cf07f201a436f8ff70d5e1a9c356803f008a026c0aa8523030e0c8c6928c8503163402022c0450a92056c6f384b919c9011601b8001008a366a01fcd43006e00046cd86af0d4e1ab400c809b007e064c022c02b1a4900fe6a180011b361abc356829b190a0a044b4402188c61abc35386ad006202b48278021096e015c00c809a802f005c0098c591a8600046cd8de11dde02b401980a50c1a36042dc801c8067000462c8d9b1a86379c6f680cf006e0a8c0d9845f018d00be0008252802f1abc3358465002e02d405d80d50a61005e00b80011b3631640098d43019e3bbc6df80251a4a00cc37286d3005e094a019c069009e0232017c0011b360e3c1518c050192360464282b9005d00ae0ab8522804b01c46248045186d005e2a48074802700cc009401587f20f42009c669002600fc0f08013007e010400b8015069e00ac012810b06b601440fc864b0c8e1abc231805307ce16743058055036e01d202acc7b0b8205ba029c0410d5a026433386690cd6008c3ed84b700323b2201fc017002a0d3c1ae866711bd00be06f90e2805708f400a4025804a22d40094025802e050c0098051002a00041f0823d004a057c0b4802b188233446878d4f019a3c62015c017002a014400983e1047a00940b4802b1866000435786a7073e235c026402b802e005402883f900260f8411e802502d2057c02a858b02860d6c06788e30dba1b8c3728f810dfa1b4c015803f00a6079c08a802e80731a9c01c4053819e352c78c8ccc807f09e414f8ee7059e0e3c68440398a9e01d2015c0cf02d2057c02a81430cd219ac10f81d922d6357c6648d090a86068a012c64b0c8e16742c58143000219a43358c29196632846548c9914c20a8436e86df1f023fdc773882d193a076401280a30f2a0efc65540258002328413c828b000a29642368caa802f00940098051002a0004334866718a636546de80cf0072298436f86e51fee1b4c00b8cb3047a1ef40408d5f01ee09e41508cdf059e024c1c68c8101b6064c19387831a3d005e0008d9514c21b7c7b1803907f219a433380f50b160f9c00b8cdf028e03c408940178002365411e813f1abe0c9c00b40258026014400a866700a600ac6248025185200640a984cf09aa30cc0e6822a804b000462086690c8e193c333823d0f7a020461d80f704f20a84616814d1866064c612803f004a1eca015c05307f20004334814f00ce08f43de808101ee09e46688cc9054200aa033c05302ae05540a783f90cd2199c3268ca91916324401c806700da078c19691ef027e152427d80a7196a167c112406d87ce22d2033c04b05a60f9c09f40538cd2199c335806d122e0f9c0e485c4805700ac3a886e111c629840a78cd88057033c323864f0cce0b3c012c38d0682036a009c05107f200540fc80010d5e1a9c33386ad0cd6355c62c8d9b1bc200e4009809b23361b747c680250f7a03dc07c8ce51a02053c37a8053122d00960008d9b02be339411e8d65019e050c78c401380a231640008d9b019e355c01c8de107f20054334866b02aa006403384b70dba3e04012802b047a1f6c6b2858b054220b40098290804b01441fc8c591aae00e40008d9b019e37840aa80670dc61bfc36f8ff7003212dc231864b0d5a09e405891eb1b9a296464280df0516127c2e98537004a1392058c0011bc2355c62c8d9b019e0f8414886af00021ab414b80ef041d029e0008ca1064e0cc400b8c9880a300c402880b118b101460288031011710142008c5280a300c462480ad1b79005600a8da300670164010c6690f09005e1508d152335005600a80010cd21abc35386ad0cd6361c6228db5054a00e412b8db103ca18742028dd504f2014423f8c77014e09f42318d711b560ae40aa81c3122900560008257057a166425d4001802e00040188015016602e415b803308e2413c0108c49111600f2010c0170172000481a802108e2038c03f808b0c5a4602045c24d1b4e000400b80b9049a11c48278033011600c2019c0b3006502e605e8001002e19a435386670d5a02e41268321001e36c205cc64b0d5a02e405f85cd002e000432440bf8166010462c40bd8c96191c05e859c817302cc00086690cce02e205ec6ad0c96005c00086490b9a02cc33486670486316402080b987a2) (ReplayFast.packedGroup 6 0x2e4fa800500021a9c35686390cd2199c0078ded1b36375c6df861f06310016003800b049600140088013000e000433486af0cce1ab43358015002e006425b84131a8626f45d281fd024625d403d802315c1005e6f080158022004c00384130822005c00086a70d5a18f43338015176e34c43108d3c802f000435386ad0c7a004c6c5801d1b7500563348667004d00160088013000e000433486a70cce1ab40028d951a7e378420984110c7a374c6de86210aee302a002c011000e000435786670d5a19ac00a8017053600140cd807b003e078c8e0802f24362974570401f8022001c357866b00f6002c12287a901ee00a48678fd300921ab4000829b0c8e193c333821314ba0d0401787dd01562342002c6ad00021abc00b829b002a004400986690d4e199c04d800511a2470465883e71309005e3338013002a245c3348017003e00940108c95004f15dc5d24021800e064c0018020804b001c35786a70d5a026c0c980031a4a0534672401f800e32a40c980031a2e053466c4017800e10440084015802e004600580070d5e1a9c3568031004a05ac0088cb3013610044fa8ca88023002c003802b0d5a0004357802705360a4c06c801f00261a9c00a801114ba153a00ac6670cd22e9469f8de10aee0052015c24b000d009e00389e3000e002c012816b003e494a002c001192a32841408004804b009c00fc0130016001c000864b0d5e199c35680e102da092c03f82271b86007c14d8975005e0aec13885cb0f99004e0098de1000e009407086690cce1ab41ad8041076e058407a40138026002c003802502da1abc35386ad005a01d457080330f5600c4015809a8067001c2098ae0805b001c334866b009607243ee90cb0a36310c20980308027002c003802502da03842f280010cd21a9c33386ad0a0e004c36d87ff00ea01042a4863d02c20b4c007401380021abc356800b000e009412580e114ba0a4c0b686690cd62e9c0e4801312ed00963578025021600cc0168199004247bc25b808e805b005c0164033805a002c0038001009601f4041402d804a00e428385e50cd200c4015802d0db616c402085af04ea17fc606402d804a00c46f0802b89a20062012c00b000e1abc35386ad004a00c4013816b013619a42d880410b5e16a45d185ff173d009e00386af0cd600b2012c00b000e00940b2816b1f490096003800b00021abc35386ad0042020c02580030135008600580070002191c327890d0105002e0058074802f01f4003400b800e19a400b8da7001600c46d883fd24fa368a005cdb10002361c00b8da70c420d6c00580070c8e193c35786a70cce1ab42a98dab0a960384784839b057a0ce4526804100fa05841694017800e104c233800701ca1274005c6690cce009424880311b620f446d1831f03de17fc0204007800e005c0058026802f005c018802b081a001c0108024805700c44fa8c4901163162013c007004b00042ae401798a619a400b80730061004633384cb096e0062005c49100e9001e000800704a6002c00880310cd2105c02c91d08047297414940118cd20fe400892750016004462783fb18a500460058023002247146e9402388120ffc1fc801593ea36f2008c6690029001e008800b000219a4333866b000e36446eb8023005600cc012802703fa09ec6058d7705923b1c1a48aee804f000400580110cd2199c0038dd7006608f435786ad004e0a4c02f8ec68067002c6d38007802200cc00382790d2e22d4009c0011b36350c13d8d80800f00d401980130022001c7638331116a000400584ab00ba366c6a18ce5006e0a8c0d780b71bda2cec0238dcd07f2115406340078066000400580130956004435786ad0526009c6cd8d431b02001c1fc80470f8e37b46678dcc800f000400886af0d5a00cc1498027000e004a013c6690cce00ac4c240078002192c3568d9b1a86009c6f682bd000d00d6019800104b100ce0088001047a361c11e8db10056007631086d48027004c11e8c448027004462c802b0cce19a40008c410016313c3108c0b119619ac01180d70d5e1ab412c8c37006643340fe829b0526073c7638c4b0662115461682a3035e0212008c0130022002c00e85991bae37b401a8d43047a36c201ac669004e0fe41ff837c804f00dc335861f13760a943348dd503fa2e8a00ec01118b1004e00880011b3500460098001002208f46c34013802600040088c4100163644205858b1a62232437282590e1a00f2009c0010022002c6c8861b0b32367a008c00b0022187431085991bb50046008858b0016004c1fc801d054a009c11e803d000212ac39386e7145a16646a34027803a0a942cc8db4803b162c008800b00260fe41168233046219ac4dd8001095619a400e8025004e096401f876f0e4e1d4437382d1185e22a413c8035014500fe1fc835b0b161ab42db804100ea271457e85370bf6344a013c3f9000212ac3338027007b16dc2d986a70cd601d487081c8804f1dbc39387510dce0b54471838d0286036a012cd3d047a369a00ec0372336375437281fd1265004e3348031007a102c0134011801619a40088031007a49d2008c00b189e1884629835b0cce0f9c1f2832d152248fc8e9400b800219a40098011008a002c620803304a6013c2cc8c5b0c3a2e8a005c011007e01140098001003a36546988d8b0aee)) (q (ReplayFast.packedGroup 5 0x2a2002c0d30fda1b5c16080051f85002e02580d30fce1d6c3f8874b0026002400b8075043a0134010863f16ce07e41ba80d50a06000c34f801d0fda1b5c110837b0216006c2ed812f0002002c144819e8037034c3f686d70fce1ebc025801707922ed46bc83bd089205d402d862307c21794037400186ea0004097826d0872006a010c01700ea08740268009137e0dec4cb401d802e007400fc21d00e9007602686010012005c1ba80d30fce004c03a80d50a06000c3f686d70f5e012c6c48c71089207e45b38097164218a45da82c10bb60a6c3ec826d013a006e1358bf88027006c0098003009a140c5ac837b14e9004e00b83750bbe004c03a401b80d6005a005c1b50582002c1c8804c802f005c08781628033425c86290690b860b340d984571e79005e00b8949002e0d1402640178926012c00c830f002d00663f380d30925005e00489bf009a124c025837b0075005602087fe80030004074401380020e1a008c0012231003e000910a801700041c94007801226d2001c00318da001a001c003000f408c5c8837b14fd001611985e52375000e0018005000e2f6c002800300161d4c513400b800600142608a92800f000c5ae8005a03e0dbc0b1834900ea2e340ea80ec8007000c1f880748007001c80f80410a2215d40048b9106de001402181cd138625ec5f78003083a1f9c3b38f2d0eae0bf2003c075203e01045c8800906de1b0c0e691b11372024454a4005a03e01045c880fd03f2027c8848a7680072a5c0218a928003001c00584130016001c03e80150d5e1a9c333866b219e00041f383e5002217f457e81e28003002c003800500021a9c356863900fa003c00a86690cce000c6cf8dc11bb637b46da862105a6092c60585771a8d000e0058007000a000435386ad0c7201f400a86690cce000c06e8061002d000e32380070026000c32680190992001400086a70d5a18e4325852516de17341274019802a002c003801300fa19ac7e9866703c6264c5704013800e002c03e80050002199c35386ad0c72005400984b7065a01dc92881e315c201ec334846f0182004407a8ded002f366c30f8dd68027001c005800f07f2005400280010d5e1a9c3568019003632f465480770496091464a8c990372026a007c0070822002e0098017000a001c334864b0c8e199c005801d001d002e00b800700161eac00a80050c96191c35786a70d5a026c00c84b7003a483a005c017000a001c325864700160076122859c802f00c400a89f51b4610046d84015800a000435686a70c6a001400386690c96191c3338de11b5609142ce80f4802700140008f988023001432586472309) (q (ReplayFast.packedGroup 4 0x61a8800100070cbc03a40018006000489a4003977600060008511000500060008ba7000a00044a0400580ea0874001c075000e0024001800501a61f9c3ad850f222900160018005000e03f451181f9075201041f8828e8007000c02681df000e03f412380aa8007001c021800b008210743f387ed0fca1f1436b8ecf001a197c2b1824f002a0dec009800f17562ec423c8002801b0e341b48007002e003481f83eb10a60fb400886130176018a00bc24f06f62a24009c38307020054020841d0fda1b5c39d87e70f8a0e341b483270cda42343af8623102e25bc4b880a10ab61cac49c85be801f1f142748a89211a25bc6ae89708017001c021837f112e001c07e81f9000a19b40259109129201e45444007800e0da40258001000e2b3c5d3800906f60252003c0750ea600045418ba7070a2862002c009137e01d400480070a2224c400289bb001626e405782c1059202ac026400b801200144dd80070a2224c42ec83f101120b2403280f31cae07e407f804b051e2642003c009000226d2002c00100ea010c00340018926005c0008a7516b20dec00f804c8003005c1ba801301a61fb436b87e70f8a012c13c8009003a1a14281800300ea1a7c10e80d5009a008431f81f916ce07ec0058849151a0064543856b040600140008261001e) (ReplayFast.packedGroup 0 0x800306d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36344 : (runProg 6 (evenMask 217) (s36344,get4 s36344 0) p36344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h78 h79 h84 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z5439,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,(R Z5851 u127 127),Z1832,Z1832⟩,⟨Z2854,(R Z6843 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4476 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1088,Z1088⟩,⟨Z2052,(R Z6086 u108 108),Z2052,Z2052⟩,⟨(R u121 Z3048 121),(R Z7591 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4842,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5651 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6286 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3412⟩,⟨⟨(R Z623 u14 14),Z5303,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u31 Z1562 31),(R (R Z5758 u42 42) u106 106),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R Z2607 u116 116),(R Z6486 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4275 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5471 u42 42) u106 106),Z917,Z917⟩,⟨Z1885,(R Z5871 u127 127),Z1885,Z1885⟩,⟨Z2897,Z6890,Z2897,Z2897⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4565 u42 42) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5572 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2081,Z6126,Z2081,Z2081⟩,⟨(R u126 Z3195 126),(R Z7743 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4889,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1338,Z5672,Z1338,Z1338⟩,⟨Z2426,(R Z6336 u108 108),Z2426,Z2426⟩,Z3469⟩,⟨⟨(R u7 Z707 7),Z5348,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u95 95),(R (R Z5775 u42 42) u106 106),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2668,Z6532,Z2668,Z2668⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4368 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),Z5499,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1928,Z5986,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7000 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4672 u127 127),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1182,Z5592,Z1182,Z1182⟩,⟨(R u99 Z2230 99),Z6172,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3305 126),(R (R Z7851 u108 108) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5221 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1393 u95 95),(R Z5704 u127 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u46 Z2465 46),Z6392,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3522⟩,⟨⟨Z783,Z5390,Z783,Z783⟩,⟨Z1718,Z5793,Z1718,Z1718⟩,⟨(R (R Z2743 u54 54) u61 61),Z6626,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4419 u93 93) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5517 u93 93),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z6032,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4809,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,Z5626,Z1217,Z1217⟩,⟨(R Z2264 u42 42),(R Z6220 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3353⟩,⟨⟨Z577,(R Z5257 u127 127),Z577,Z577⟩,⟨(R u84 Z1440 84),(R (R Z5731 u102 102) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2524 57),(R Z6436 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3570⟩,⟨⟨(R u1 Z825 1),(R Z5422 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1794 99),Z5820,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u126 Z2816 126),(R (R Z6694 u108 108) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4020,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5453 u127 127),Z897,Z897⟩,⟨Z1836,(R Z5859 u127 127),Z1836,Z1836⟩,⟨Z2863,Z6858,Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4519 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1105,Z1105⟩,⟨Z2056,Z6100,Z2056,Z2056⟩,⟨Z3071,(R (R Z7595 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z436,(R (R Z4859 u42 42) u106 106),Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5660 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z6298,Z2402,Z2402⟩,Z3422⟩,⟨⟨(R u78 Z679 78),Z5308,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u31 Z1574 31),(R (R Z5762 u42 42) u106 106),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2612 u116 116),(R Z6496 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4313 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5483,Z943,Z943⟩,⟨Z1897,Z5958,Z1897,Z1897⟩,⟨(R (R Z2904 u54 54) u64 64),Z6896,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4576 u42 42) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5577 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u57 Z2097 57),Z6138,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z514,(R Z4900 u127 127),Z514,Z514⟩,⟨(R u31 Z1358 31),(R Z5686 u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2432,Z6348,Z2432,Z2432⟩,Z3475⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R (R Z5779 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2674,(R Z6552 u28 28),Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4381 u42 42) u93 93) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z5504,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1935 46),Z5998,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2950 121),(R Z7049 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4720 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R (R Z5608 u42 42) u106 106),Z1197,Z1197⟩,⟨(R Z2238 u108 108),Z6182,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3318⟩,⟨⟨Z550,(R (R (R Z5225 u42 42) u93 93) u106 106),Z550,Z550⟩,⟨(R u84 Z1425 84),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2489,Z6400,Z2489,Z2489⟩,Z3530⟩,⟨⟨(R u78 Z798 78),Z5406,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1736 u42 42),Z5799,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2758,(R Z6660 u108 108),Z2758,Z2758⟩,Z3806⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4429 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1049,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6046,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7449 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5637 u127 127),Z1222,Z1222⟩,⟨(R u46 Z2297 46),Z6232,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3372⟩,⟨⟨Z584,(R (R Z5268 u42 42) u106 106),Z584,Z584⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5740 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6446,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3608⟩,⟨⟨(R u65 Z845 65),(R Z5426 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1803 99),(R Z5827 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2827,(R Z6704 u116 116),Z2827,Z2827⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4197 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R (R Z5463 u102 102) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1848 99),Z5863,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2874,(R Z6876 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z247,(R (R Z4552 u102 102) u127 127),Z247,Z247⟩,⟨Z1123,(R Z5559 u93 93),Z1123,Z1123⟩,⟨Z2073,Z6110,Z2073,Z2073⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7650 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4863 u42 42) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5664 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2411,Z6308,Z2411,Z2411⟩,Z3428⟩,⟨⟨(R u78 Z684 78),(R (R Z5317 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5767 u42 42) u106 106) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,Z3692⟩⟩,⟨⟨⟨Z35,(R (R Z4331 u42 42) u106 106),Z35,Z35⟩,⟨(R u84 Z950 84),Z5488,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,Z5968,Z1914,Z1914⟩,⟨Z2924,Z6900,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4584 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5582 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 Z2125 121),Z6152,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3208 126),(R Z7808 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z519,(R (R Z5198 u42 42) u106 106),Z519,Z519⟩,⟨Z1375,Z5695,Z1375,Z1375⟩,⟨(R (R Z2451 u79 79) u127 127),Z6358,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R (R Z5374 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5783 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2683,(R (R Z6562 u28 28) u116 116),Z2683,Z2683⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4392 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5508 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1947 u54 54),Z6012,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2954 121),Z7158,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4774 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R (R Z5612 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z6190,Z2250,Z2250⟩,Z3325⟩,⟨⟨Z557,Z5235,Z557,Z557⟩,⟨(R u84 Z1429 84),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2504 u110 110),Z6408,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3547⟩,⟨⟨Z802,(R Z5411 u127 127),Z802,Z802⟩,⟨(R (R Z1759 u102 102) u106 106),Z5805,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2769,Z6672,Z2769,Z2769⟩,Z3824⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4437,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1072,(R Z5530 u93 93),Z1072,Z1072⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6056,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3021 57),(R Z7520 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4823 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R Z5642 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,Z3378⟩,⟨⟨(R Z595 u108 108),(R (R Z5273 u42 42) u106 106),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1544 126),(R Z5745 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2550 121),(R Z6454 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩,⟨⟨(R u65 Z853 65),(R (R Z5430 u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5834 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2836,Z6713,Z2836,Z2836⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R Z5467 u42 42) u106 106),Z908,Z908⟩,⟨Z1871,(R Z5867 u127 127),Z1871,Z1871⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4560 u42 42) u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1127,(R (R Z5565 u93 93) u127 127),Z1127,Z1127⟩,⟨(R Z2077 u102 102),Z6118,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7696 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R (R Z5668 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2417,Z6320,Z2417,Z2417⟩,Z3443⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5336 u93 93),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1653 u95 95),(R (R Z5771 u42 42) u106 106),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u99 Z2658 99),Z6524,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4355,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),Z5495,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1922 u102 102),Z5976,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2928,(R Z6980 u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z322 71),Z4624,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5588 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z6162 u116 116),Z2196,Z2196⟩,⟨(R u126 Z3301 126),(R Z7814 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5214,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1389 u95 95),Z5699,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u46 Z2455 46),Z6370,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3506⟩,⟨⟨Z777,(R (R Z5378 u42 42) u106 106),Z777,Z777⟩,⟨(R u65 Z1703 65),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z6608,Z2719,Z2719⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4407 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5513 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6022 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4803 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1210,Z1210⟩,⟨Z2260,Z6202,Z2260,Z2260⟩,Z3337⟩,⟨⟨(R Z571 u28 28),(R Z5246 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1434 84),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2515 57),Z6428,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3563⟩,⟨⟨Z811,(R Z5418 u93 93),Z811,Z811⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5815 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2803 126),(R Z6684 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3829⟩⟩,⟨⟨⟨Z185,Z4455,Z185,Z185⟩,⟨Z1076,(R (R Z5535 u93 93) u102 102),Z1076,Z1076⟩,⟨Z2041,(R Z6064 u28 28),Z2041,Z2041⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4835,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5647,Z1235,Z1235⟩,⟨(R Z2342 u110 110),Z6272,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3385⟩,⟨⟨Z599,Z5285,Z599,Z599⟩,⟨(R u31 Z1556 31),(R (R Z5754 u42 42) u106 106),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6476,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3632⟩,⟨⟨Z864,Z5435,Z864,Z864⟩,⟨Z1818,Z5844,Z1818,Z1818⟩,⟨Z2849,(R Z6760 u108 108),Z2849,Z2849⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4000,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),Z5441,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨Z2855,(R (R Z6844 u28 28) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4485,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5545 u42 42) u93 93) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2053,Z6092,Z2053,Z2053⟩,⟨(R u121 Z3058 121),(R Z7592 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4848 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z5652 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6288 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3413⟩,⟨⟨Z625,Z5304,Z625,Z625⟩,⟨(R u31 Z1563 31),(R (R Z5759 u42 42) u106 106),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R Z2608 u116 116),(R Z6488 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4276 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5472 u42 42) u106 106) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z5872 u127 127),Z1888,Z1888⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6891 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4567 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5573 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2082 u102 102),Z6128,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3197 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4891,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,Z5673,Z1339,Z1339⟩,⟨Z2427,Z6340,Z2427,Z2427⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R (R Z5353 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R (R Z5776 u42 42) u106 106),Z1658,Z1658⟩,⟨Z2669,(R Z6538 u28 28),Z2669,Z2669⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4372 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),Z5500,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1929 46),Z5988,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z2946 57),(R Z7025 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4683,Z334,Z334⟩,⟨Z1184,(R Z5597 u127 127),Z1184,Z1184⟩,⟨(R u99 Z2232 99),Z6174,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3306 126),(R Z7852 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,(R Z5222 u93 93),Z546,Z546⟩,⟨Z1421,Z5705,Z1421,Z1421⟩,⟨(R u46 Z2467 46),(R Z6394 u116 116),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3524⟩,⟨⟨(R u78 Z795 78),Z5394,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1724,Z5794,Z1724,Z1724⟩,⟨(R (R Z2744 u54 54) u61 61),Z6628,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨Z141,(R (R Z4420 u93 93) u127 127),Z141,Z141⟩,⟨Z1044,(R Z5518 u93 93),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6036,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2963 121),(R Z7359 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4811,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),Z5628,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2266 u42 42),Z6224,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3355⟩,⟨⟨Z578,(R (R (R Z5258 u42 42) u102 102) u106 106),Z578,Z578⟩,⟨Z1443,(R Z5734 u102 102),Z1443,Z1443⟩,⟨(R u121 Z2535 121),Z6440,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩,⟨⟨(R u1 Z827 1),(R Z5423 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 Z1796 99),Z5821,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2821 u102 102),(R Z6698 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,(R (R (R Z5454 u42 42) u102 102) u106 106),Z899,Z899⟩,⟨Z1837,Z5860,Z1837,Z1837⟩,⟨Z2864,(R Z6859 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4524 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1108,Z1108⟩,⟨Z2061,Z6102,Z2061,Z2061⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7596 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4860 u42 42) u106 106),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5661 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z6300,Z2404,Z2404⟩,Z3424⟩,⟨⟨(R u78 Z680 78),(R Z5309 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u31 Z1579 31),(R (R Z5763 u42 42) u106 106),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2613,Z6502,Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4315 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z5484,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,Z5960,Z1908,Z1908⟩,⟨Z2907,(R Z6897 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4580 u42 42) u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R Z5578 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2105 u42 42),Z6146,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3203 126),(R (R Z7761 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z515,Z4901,Z515,Z515⟩,⟨(R Z1365 u28 28),Z5691,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,Z6350,Z2438,Z2438⟩,Z3489⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5365 u102 102),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5780 u42 42) u106 106),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2677,(R (R Z6554 u28 28) u108 108),Z2677,Z2677⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),(R Z5505 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R Z7078 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4721,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,(R (R Z5609 u42 42) u106 106),Z1198,Z1198⟩,⟨Z2247,Z6184,Z2247,Z2247⟩,Z3319⟩,⟨⟨Z551,(R Z5227 u93 93),Z551,Z551⟩,⟨Z1426,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1426,Z1426⟩,⟨(R (R Z2501 u108 108) u110 110),Z6402,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3531⟩,⟨⟨(R u78 Z799 78),(R Z5407 u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1738 u42 42),Z5800,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2761,Z6664,Z2761,Z2761⟩,Z3818⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4431 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1053,(R Z5524 u93 93),Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z6048,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7483 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4817 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z5638,Z1223,Z1223⟩,⟨(R u46 Z2299 46),Z6236,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3373⟩,⟨⟨Z586,(R (R Z5269 u42 42) u106 106),Z586,Z586⟩,⟨(R u126 Z1539 126),(R Z5741 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2544 121),Z6448,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3609⟩,⟨⟨(R u65 Z847 65),(R Z5427 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1805 99),Z5829,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2828,Z6708,Z2828,Z2828⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4199 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R (R Z5464 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1851 99),Z5864,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2875 u127 127),(R (R Z6879 u108 108) u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4553 u42 42) u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1124,(R Z5560 u93 93),Z1124,Z1124⟩,⟨Z2074,Z6112,Z2074,Z2074⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7651 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4864 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5665 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2412,(R Z6310 u28 28),Z2412,Z2412⟩,Z3430⟩,⟨⟨(R u78 Z689 78),Z5323,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1646,(R (R Z5768 u42 42) u106 106),Z1646,Z1646⟩,⟨(R u99 Z2651 99),Z6516,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4332 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5489,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1919 u102 102),Z5970,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2925 u116 116),(R Z6913 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5583 u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6154 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7810 u116 116),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z522,(R Z5208 u93 93),Z522,Z522⟩,⟨Z1376,Z5696,Z1376,Z1376⟩,⟨(R (R Z2452 u79 79) u127 127),Z6360,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3501⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5375 u42 42) u106 106),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5784 u42 42) u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2689 u20 20),(R (R Z6564 u28 28) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4396 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5509 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z6014 u108 108),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7198 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4789 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,(R (R Z5613 u42 42) u106 106),Z1206,Z1206⟩,⟨Z2251,Z6192,Z2251,Z2251⟩,Z3326⟩,⟨⟨Z559,(R (R Z5237 u42 42) u106 106),Z559,Z559⟩,⟨(R u84 Z1431 84),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6410 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3548⟩,⟨⟨Z803,(R Z5414 u127 127),Z803,Z803⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5806 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2770,(R Z6674 u108 108),Z2770,Z2770⟩,Z3825⟩⟩,⟨⟨⟨Z182,Z4441,Z182,Z182⟩,⟨(R Z1073 u93 93),(R (R Z5531 u93 93) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2023 71),Z6058,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7530 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4825 u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z5643,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2332,Z6252,Z2332,Z2332⟩,Z3380⟩,⟨⟨(R Z596 u108 108),(R (R Z5274 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5750 u102 102),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2551 121),(R Z6456 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3616⟩,⟨⟨(R u65 Z854 65),Z5431,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5836 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2839,(R Z6738 u28 28),Z2839,Z2839⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4243,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R Z5468 u42 42) u106 106),Z909,Z909⟩,⟨Z1873,(R Z5868 u127 127),Z1873,Z1873⟩,⟨Z2884,Z6887,Z2884,Z2884⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4561 u42 42) u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1128,(R Z5566 u93 93),Z1128,Z1128⟩,⟨(R Z2078 u102 102),Z6120,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7727 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z477 78),Z4869,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1328,(R (R Z5669 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2418,Z6328,Z2418,Z2418⟩,Z3445⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5337 u93 93),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1654 u95 95),(R (R Z5772 u42 42) u106 106),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u99 Z2659 99),(R Z6526 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4356,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5496,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨(R Z2929 u116 116),(R Z6990 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4627,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5589,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R Z6164 u116 116),Z2212,Z2212⟩,⟨(R u126 Z3302 126),(R (R Z7838 u108 108) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5216,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1390 u95 95),Z5700,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2459,Z6380,Z2459,Z2459⟩,Z3517⟩,⟨⟨(R Z779 u14 14),(R (R Z5379 u42 42) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z6610,Z2735,Z2735⟩,Z3789⟩⟩,⟨⟨⟨Z87,(R Z4408 u93 93),Z87,Z87⟩,⟨Z1023,(R Z5514 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6026,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z7279 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4804,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,Z5619,Z1212,Z1212⟩,⟨Z2261,Z6212,Z2261,Z2261⟩,Z3341⟩,⟨⟨Z573,(R (R Z5248 u42 42) u106 106),Z573,Z573⟩,⟨(R u84 Z1435 84),(R Z5719 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),Z6430,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R Z5419 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5817,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2807 126),Z6686,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4456,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,(R (R Z5538 u93 93) u102 102),Z1077,Z1077⟩,⟨Z2042,Z6072,Z2042,Z2042⟩,⟨(R u57 Z3034 57),(R Z7576 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4837 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5648,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u110 110),Z6276,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3386⟩,⟨⟨Z615,Z5289,Z615,Z615⟩,⟨(R u31 Z1557 31),(R (R Z5755 u42 42) u106 106),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6478 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3633⟩,⟨⟨Z873,Z5436,Z873,Z873⟩,⟨Z1829,(R Z5846 u127 127),Z1829,Z1829⟩,⟨Z2850,(R Z6789 u108 108),Z2850,Z2850⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4011 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R (R Z5444 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨Z2857,(R (R Z6846 u28 28) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4512 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5546 u42 42) u93 93) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2054,(R Z6094 u116 116),Z2054,Z2054⟩,⟨(R u121 Z3059 121),(R (R Z7593 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6292,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3415⟩,⟨⟨(R u78 Z632 78),Z5305,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u31 Z1566 31),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R Z2610 u116 116),Z6492,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4303,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z5480 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z5954,Z1893,Z1893⟩,⟨(R (R Z2900 u54 54) u64 64),Z6893,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4569 u42 42) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5575 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z6130 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3199 126),(R Z7747 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,Z4892,Z493,Z493⟩,⟨Z1340,(R Z5679 u127 127),Z1340,Z1340⟩,⟨Z2428,(R Z6342 u116 116),Z2428,Z2428⟩,Z3471⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5358,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1659,(R (R Z5777 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2671,(R Z6548 u28 28),Z2671,Z2671⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4377 u93 93) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),(R Z5502 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R Z5990 u28 28),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7032 u108 108) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4691 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1186,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1186,Z1186⟩,⟨(R u99 Z2233 99),Z6176,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R Z3315 u127 127)⟩,⟨⟨Z547,(R Z5223 u93 93),Z547,Z547⟩,⟨(R u84 Z1422 84),(R Z5706 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2472,(R Z6396 u116 116),Z2472,Z2472⟩,Z3527⟩,⟨⟨(R u78 Z796 78),Z5403,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1734 u42 42),Z5796,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2748,Z6656,Z2748,Z2748⟩,Z3803⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4421,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,(R Z5519 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z6040,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),(R (R Z7393 u108 108) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4812 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),Z5629,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2268 u42 42),(R Z6226 u116 116),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3357⟩,⟨⟨Z580,(R Z5260 u102 102),Z580,Z580⟩,⟨(R u31 Z1458 31),(R Z5736 u102 102),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u121 Z2538 121),(R Z6442 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R Z5424 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1797 99),(R Z5822 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2825,(R Z6700 u108 108),Z2825,Z2825⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4047 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z901 84),(R Z5456 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1838,(R Z5861 u127 127),Z1838,Z1838⟩,⟨(R Z2872 u127 127),(R Z6861 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4528 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),Z1114,Z1114⟩,⟨Z2062,Z6104,Z2062,Z2062⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7628 u108 108) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z443,(R (R Z4861 u42 42) u106 106),Z443,Z443⟩,⟨Z1288,(R (R Z5662 u102 102) u127 127),Z1288,Z1288⟩,⟨Z2407,Z6304,Z2407,Z2407⟩,Z3425⟩,⟨⟨(R u78 Z681 78),Z5310,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1606,(R (R Z5765 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2620,Z6504,Z2620,Z2620⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z5485,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1909,Z5962,Z1909,Z1909⟩,⟨Z2914,Z6898,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4581 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5580 u93 93) u127 127),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2121 121),Z6148,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z517,(R Z4902 u127 127),Z517,Z517⟩,⟨Z1369,(R Z5692 u127 127),Z1369,Z1369⟩,⟨(R Z2449 u79 79),Z6354,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3491⟩,⟨⟨(R u7 Z720 7),(R Z5366 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R Z5781 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z6558 u28 28),Z2678,Z2678⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),Z5506,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u46 Z1939 46),Z6008,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2952 121),(R Z7097 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4725 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1202,(R (R Z5610 u42 42) u106 106),Z1202,Z1202⟩,⟨Z2248,Z6186,Z2248,Z2248⟩,Z3321⟩,⟨⟨Z553,(R Z5231 u93 93),Z553,Z553⟩,⟨Z1427,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1427,Z1427⟩,⟨(R (R Z2502 u108 108) u110 110),Z6404,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3545⟩,⟨⟨(R u78 Z800 78),Z5409,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1741,Z5802,Z1741,Z1741⟩,⟨Z2766,(R Z6666 u116 116),Z2766,Z2766⟩,Z3822⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4432 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1056,(R Z5527 u93 93),Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z6052,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z7491 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z386,(R Z4818 u93 93),Z386,Z386⟩,⟨Z1224,Z5639,Z1224,Z1224⟩,⟨(R u46 Z2302 46),Z6240,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3375⟩,⟨⟨Z589,(R (R Z5270 u42 42) u106 106),Z589,Z589⟩,⟨(R u126 Z1541 126),(R (R Z5742 u102 102) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),Z6450,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨(R u65 Z849 65),(R Z5428 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1808 99),(R Z5831 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2830,(R Z6710 u116 116),Z2830,Z2830⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4207,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),(R (R Z5465 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1857,(R Z5865 u127 127),Z1857,Z1857⟩,⟨(R Z2876 u127 127),Z6884,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4555 u42 42) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1125,(R Z5562 u93 93),Z1125,Z1125⟩,⟨Z2075,Z6114,Z2075,Z2075⟩,⟨(R Z3119 u116 116),(R (R Z7683 u108 108) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4865 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5666 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,(R Z6312 u28 28),Z2413,Z2413⟩,Z3437⟩,⟨⟨(R u78 Z692 78),Z5325,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1649,(R (R Z5769 u42 42) u106 106),Z1649,Z1649⟩,⟨(R u99 Z2655 99),(R Z6518 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4340,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,Z5490,Z958,Z958⟩,⟨(R Z1920 u102 102),Z5972,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2926 u116 116),(R Z6957 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5586 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6158,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u31 Z3231 31),(R Z7812 u108 108),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z529,Z5209,Z529,Z529⟩,⟨Z1377,(R Z5697 u127 127),Z1377,Z1377⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6362 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3503⟩,⟨⟨Z758,(R (R Z5376 u42 42) u106 106),Z758,Z758⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2690 u20 20),(R Z6566 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4399 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5510 u93 93) u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z6016 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7217 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4799 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R (R Z5614 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2252,(R Z6194 u28 28),Z2252,Z2252⟩,Z3327⟩,⟨⟨Z561,Z5241,Z561,Z561⟩,⟨Z1432,(R (R (R Z5714 u42 42) u102 102) u106 106),Z1432,Z1432⟩,⟨(R u57 Z2509 57),(R Z6412 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩,⟨⟨Z804,Z5415,Z804,Z804⟩,⟨(R Z1761 u102 102),Z5808,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2771,Z6680,Z2771,Z2771⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4449,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1074 u93 93),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R (R Z7562 u108 108) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4828 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,Z5644,Z1228,Z1228⟩,⟨Z2334,(R Z6256 u28 28),Z2334,Z2334⟩,Z3382⟩,⟨⟨(R Z597 u108 108),(R (R Z5275 u42 42) u106 106),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5751 u102 102) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2560,Z6472,Z2560,Z2560⟩,Z3619⟩,⟨⟨(R u65 Z856 65),(R Z5432 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5837 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2847,(R Z6744 u108 108),Z2847,Z2847⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4255,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R (R Z5469 u42 42) u106 106),Z910,Z910⟩,⟨Z1876,Z5869,Z1876,Z1876⟩,⟨Z2885,Z6888,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4563 u42 42) u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1129,(R Z5568 u93 93),Z1129,Z1129⟩,⟨(R Z2079 u102 102),Z6122,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7728 u108 108) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4875 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,(R (R Z5670 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2423,Z6332,Z2423,Z2423⟩,Z3446⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5340,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1655 u95 95),(R (R (R Z5773 u42 42) u106 106) u127 127),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2661 u116 116),(R Z6528 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4359,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z5497,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,Z5980,Z1925,Z1925⟩,⟨(R Z2930 u116 116),(R Z6996 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4648 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5590,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2214 u35 35),Z6166,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3303 126),(R (R Z7844 u108 108) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z543 u67 67),Z5218,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1391,(R Z5701 u127 127),Z1391,Z1391⟩,⟨Z2461,Z6382,Z2461,Z2461⟩,Z3519⟩,⟨⟨(R Z780 u14 14),(R (R Z5380 u42 42) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1712,Z5790,Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6614 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4409 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R Z5515 u93 93),Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z6028,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z7283 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4807,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R Z5624 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2262,Z6216,Z2262,Z2262⟩,Z3351⟩,⟨⟨Z574,Z5252,Z574,Z574⟩,⟨(R u84 Z1437 84),(R Z5726 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2521 57),Z6432,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3566⟩,⟨⟨(R u1 Z817 1),(R (R Z5420 u93 93) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1792 99),Z5818,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u126 Z2809 126),Z6688,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3832⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4468 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1079,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1079,Z1079⟩,⟨Z2044,Z6080,Z2044,Z2044⟩,⟨(R u121 Z3046 121),(R Z7578 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4839 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5649 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u110 110),(R Z6280 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3388⟩,⟨⟨(R Z620 u14 14),Z5299,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u31 Z1559 31),(R (R Z5756 u42 42) u106 106),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨Z2596,(R Z6480 u108 108),Z2596,Z2596⟩,Z3635⟩,⟨⟨Z882,Z5437,Z882,Z882⟩,⟨Z1830,(R Z5849 u127 127),Z1830,Z1830⟩,⟨Z2851,(R Z6808 u28 28),Z2851,Z2851⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4012 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z5449,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1835,(R Z5856 u127 127),Z1835,Z1835⟩,⟨Z2858,(R Z6847 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4516 u42 42) u102 102) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R (R Z5547 u42 42) u93 93) u106 106),Z1103,Z1103⟩,⟨Z2055,(R Z6096 u116 116),Z2055,Z2055⟩,⟨(R u121 Z3060 121),(R Z7594 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4856 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5656 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z6296,Z2401,Z2401⟩,Z3417⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5307,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u31 Z1569 31),(R (R Z5761 u42 42) u106 106),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2611,(R Z6494 u28 28),Z2611,Z2611⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4311 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z5482,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,Z5956,Z1894,Z1894⟩,⟨(R (R Z2902 u54 54) u64 64),Z6895,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4571 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z6132 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z503,Z4895,Z503,Z503⟩,⟨Z1341,Z5680,Z1341,Z1341⟩,⟨Z2429,(R Z6344 u116 116),Z2429,Z2429⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R Z5362 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2672,(R Z6550 u28 28),Z2672,Z2672⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4380 u93 93) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),Z5503,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u46 Z1933 46),(R Z5992 u28 28),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4719 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R (R Z5607 u102 102) u127 127),Z1196,Z1196⟩,⟨(R u99 Z2235 99),Z6180,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3317⟩,⟨⟨Z548,(R (R Z5224 u93 93) u102 102),Z548,Z548⟩,⟨Z1423,(R Z5707 u127 127),Z1423,Z1423⟩,⟨Z2488,Z6398,Z2488,Z2488⟩,Z3528⟩,⟨⟨(R u78 Z797 78),Z5405,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1735,Z5797,Z1735,Z1735⟩,⟨Z2757,(R Z6658 u108 108),Z2757,Z2757⟩,Z3805⟩⟩,⟨⟨⟨Z163,(R Z4428 u102 102),Z163,Z163⟩,⟨Z1047,(R (R Z5520 u93 93) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z6044,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4813 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),(R Z5631 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2295,(R Z6228 u116 116),Z2295,Z2295⟩,Z3359⟩,⟨⟨Z583,(R Z5261 u102 102),Z583,Z583⟩,⟨(R u31 Z1461 31),(R Z5738 u102 102),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2541 121),(R Z6444 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨(R u65 Z843 65),(R Z5425 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1799 99),Z5826,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2826,(R Z6702 u116 116),Z2826,Z2826⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4048 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z902 84),(R Z5459 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1845 99),(R Z5862 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2873 u127 127),(R Z6874 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4548 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5551 u93 93),Z1118,Z1118⟩,⟨Z2064,Z6108,Z2064,Z2064⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7641 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z454,(R (R Z4862 u42 42) u106 106),Z454,Z454⟩,⟨Z1296,(R (R Z5663 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2409,Z6306,Z2409,Z2409⟩,Z3427⟩,⟨⟨(R u78 Z683 78),(R Z5311 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u31 Z1614 31),(R (R Z5766 u42 42) u106 106),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2634 u35 35),Z6512,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3691⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4328 u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z948 84),(R Z5487 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,Z5964,Z1911,Z1911⟩,⟨Z2920,(R Z6899 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4583 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5581 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3206 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z518,Z5196,Z518,Z518⟩,⟨Z1370,Z5693,Z1370,Z1370⟩,⟨(R (R Z2450 u79 79) u127 127),Z6356,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3498⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5373 u42 42) u106 106),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1694 65),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R Z6560 u28 28),Z2680,Z2680⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4389 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R Z5507 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z1942 46),Z6010,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2953 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4727 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),(R (R Z5611 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2249,Z6188,Z2249,Z2249⟩,Z3323⟩,⟨⟨Z555,(R (R Z5234 u93 93) u127 127),Z555,Z555⟩,⟨(R u84 Z1428 84),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6406,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3546⟩,⟨⟨Z801,Z5410,Z801,Z801⟩,⟨Z1754,Z5804,Z1754,Z1754⟩,⟨Z2767,(R Z6668 u116 116),Z2767,Z2767⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4436,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1070 u93 93),(R Z5529 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6054,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3020 57),(R Z7510 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4822 u93 93),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5641,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2304 46),Z6244,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3376⟩,⟨⟨(R Z594 u108 108),(R (R Z5272 u42 42) u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5744 u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2548 121),Z6452,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨(R u65 Z851 65),(R Z5429 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5832,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2833,(R Z6712 u116 116),Z2833,Z2833⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4213 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),(R (R Z5466 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5866,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2877 u127 127),Z6885,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z270,(R (R Z4556 u42 42) u106 106),Z270,Z270⟩,⟨Z1126,(R Z5563 u93 93),Z1126,Z1126⟩,⟨Z2076,Z6116,Z2076,Z2076⟩,⟨(R Z3120 u108 108),(R (R Z7693 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z469,(R (R Z4866 u42 42) u106 106),Z469,Z469⟩,⟨Z1317,(R (R Z5667 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2415,Z6318,Z2415,Z2415⟩,Z3441⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5330 u42 42) u93 93) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1652,(R (R Z5770 u42 42) u106 106),Z1652,Z1652⟩,⟨(R u99 Z2656 99),(R Z6520 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4347,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z5494,Z961,Z961⟩,⟨(R Z1921 u102 102),Z5974,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2927 u116 116),(R Z6961 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4591,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5587 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7813 u108 108) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R (R Z5212 u42 42) u106 106),Z535,Z535⟩,⟨(R Z1388 u95 95),Z5698,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2454,(R Z6364 u28 28),Z2454,Z2454⟩,Z3505⟩,⟨⟨Z775,(R (R Z5377 u42 42) u106 106),Z775,Z775⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5786 u42 42) u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2691 u20 20),(R Z6568 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4405 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5511 u42 42) u93 93) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6020,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7235,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4800,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R (R Z5615 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2259,(R Z6196 u28 28),Z2259,Z2259⟩,Z3335⟩,⟨⟨Z564,Z5243,Z564,Z564⟩,⟨Z1433,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1433,Z1433⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3551⟩,⟨⟨(R Z809 u79 79),(R Z5416 u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1762 u106 106),(R Z5810 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2800 126),(R Z6682 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4453,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1075 u93 93),(R (R Z5534 u93 93) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2031,(R Z6062 u28 28),Z2031,Z2031⟩,⟨(R u57 Z3030 57),(R Z7566 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,(R Z5646 u127 127),Z1232,Z1232⟩,⟨Z2336,Z6264,Z2336,Z2336⟩,Z3384⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5276 u42 42) u106 106) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u31 Z1554 31),(R (R Z5753 u42 42) u106 106),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2576,Z6474,Z2576,Z2576⟩,Z3620⟩,⟨⟨Z859,(R (R Z5433 u42 42) u106 106),Z859,Z859⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5842 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2848,(R Z6754 u28 28),Z2848,Z2848⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4259 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R (R Z5470 u42 42) u106 106),Z915,Z915⟩,⟨Z1879,(R Z5870 u127 127),Z1879,Z1879⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4564 u42 42) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1132 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u102 102),Z6124,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7729 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z480,(R Z4882 u127 127),Z480,Z480⟩,⟨Z1337,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1337,Z1337⟩,⟨Z2425,(R Z6334 u108 108),Z2425,Z2425⟩,Z3447⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5342 u42 42) u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1656 u95 95),(R (R Z5774 u42 42) u106 106),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2667,Z6530,Z2667,Z2667⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4367 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z5498 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1926 46),Z5984,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2939 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4651,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1177 u95 95),Z5591,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u99 Z2226 99),Z6168,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3304 126),(R Z7850 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5220,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1392 u95 95),Z5702,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2463,(R Z6386 u108 108),Z2463,Z2463⟩,Z3521⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5381 u42 42) u106 106) u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1715,Z5791,Z1715,Z1715⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6622 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4411 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5516 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R (R Z7288 u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4808,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),Z5625,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2263 u42 42),(R Z6218 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3352⟩,⟨⟨Z575,Z5253,Z575,Z575⟩,⟨(R u84 Z1438 84),(R Z5728 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2522 57),(R Z6434 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3568⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1793 99),Z5819,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u126 Z2813 126),(R Z6692 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3833⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4473 u42 42) u106 106),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1082,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1082,Z1082⟩,⟨Z2047,Z6084,Z2047,Z2047⟩,⟨(R u121 Z3047 121),(R Z7589 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4840,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5650,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2346 u110 110),Z6284,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3390⟩,⟨⟨(R Z621 u14 14),Z5301,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u31 Z1560 31),(R (R Z5757 u42 42) u106 106),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2605,Z6484,Z2605,Z2605⟩,Z3637⟩,⟨⟨(R Z885 u20 20),Z5438,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,Z5850,Z1831,Z1831⟩,⟨Z2852,(R Z6840 u28 28),Z2852,Z2852⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36344 ok36344)
