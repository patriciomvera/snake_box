import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 1130493675819008012) (lf 123705863938201) (lf 123705863938201)) (lf 127007486189767) (lf 7584211047)) (node (node (lf 647199) (lf 9150611975841031946284) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 1130494776672829472) (lf 1400875) (lf 1400875)) (lf 16040714439) (lf 16577650871)) (node (node (lf 30238650343447) (lf 131954818023496) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124835161333678096) (lf 1130511271360757822) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 12691792317210438467608) (lf 3424537)) (node (node (lf 981871590655615122) (lf 131956428636256) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953559221) (lf 7969669061156398088212) (lf 12953559221) (lf 12953559221)) (lf 7181475939) (lf 3318163))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 1130485979774369812) (lf 11208532131) (lf 11208532131)) (lf 1477229061188665352) (lf 8855513644349823500462)) (node (node (lf 3288604689) (lf 119858847760436) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 1103475378200330276) (lf 26941055131685) (lf 26941055131685)) (lf 16175079569) (lf 1941693)) (node (node (lf 118209782210711) (lf 131956025983066) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187603) (lf 1130522267014070342) (lf 3557187603) (lf 3557187603)) (lf 6107521051) (lf 3227943)) (node (node (lf 103914654638235) (lf 8855491115348650704982) (lf 103914654638235) (lf 103914654638235)) (node (lf 864796144030826654) (lf 104463671476246) (lf 864796144030826654) (lf 864796144030826654)) (lf 195719848542244) (lf 3408241))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 1130488178931875862) (lf 15369281699) (lf 15369281699)) (lf 1486246157188972619) (lf 2023669)) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 1130500274633703462) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3219847)) (node (node (lf 48930482233353) (lf 126456722931776) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058197) (lf 1130534362850115672) (lf 12685058197) (lf 12685058197)) (lf 6376087639) (lf 3424565)) (node (node (lf 4228112407) (lf 1103464381204840456) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 104464745218086) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 3219847))) (node (node (node (lf 1155085) (lf 105564659515436) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109418018) (lf 1103469879971020826) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 129755929673868) (lf 2040053)) (node (node (lf 29138736029701) (lf 8486484158687564480566) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226795) (lf 1130522265135022122) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571222) (lf 3178765)) (node (node (lf 10805780617) (lf 125357748158536) (lf 10805780617) (lf 10805780617)) (node (lf 16577454263) (lf 7969849198544423469064) (lf 16577454263) (lf 16577454263)) (lf 1843297) (lf 3162439)) (node (node (lf 35736342732825) (lf 1130512367248523272) (lf 35736342732825) (lf 35736342732825)) (node (lf 13490495683) (lf 130854635290686) (lf 13490495683) (lf 13490495683)) (lf 9224444023324234498218) (lf 98966247473176)))) (node (node (node (node (lf 548883) (lf 8043744270026546003992) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 1103478675124649996) (lf 123708011454617) (lf 123708011454617)) (lf 127008023109831) (lf 7449960551)) (node (node (lf 1433745) (lf 100067638165556) (lf 1433745) (lf 1433745)) (node (lf 1342130966160048171) (lf 1130511269347491872) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1974479) (lf 206716307161176)) (node (node (lf 10256777031044749778962) (lf 1867876) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16174686383) (lf 1130525565012131902) (lf 16174686383) (lf 16174686383)) (lf 123709622509721) (lf 3244315)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7969849205141493235732) (lf 12685058205) (lf 12685058205)) (lf 15504023779) (lf 3375461))) (node (node (node (lf 2483134469) (lf 119857237147676) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 1130494775867523092) (lf 15235080355) (lf 15235080355)) (lf 13490512009) (lf 1974385)) (node (node (lf 1187981) (lf 131953475846196) (lf 1187981) (lf 1187981)) (node (lf 1351106279510458404) (lf 1130507971080994852) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6107586627) (lf 210014640652350)) (node (node (lf 963870386419859607) (lf 128658162139236) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12282388643) (lf 16845946950) (lf 12282388643) (lf 12282388643)) (lf 1126021967331868826) (lf 3195179)) (node (node (lf 846764701413228692) (lf 8634112174264247173210) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028272) (lf 8781623039076013375510) (lf 175926223028272) (lf 175926223028272)) (lf 1099008066820260036) (lf 3359091))) (node (node (node (lf 13745036271621) (lf 98967589650476) (lf 13745036271621) (lf 13745036271621)) (node (lf 15369347237) (lf 1130496975025029142) (lf 15369347237) (lf 15369347237)) (lf 14698504387) (lf 2007219)) (node (node (lf 10403111059) (lf 8265042165009354391606) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 1130514568285077542) (lf 7449485359) (lf 7449485359)) (lf 103367511432038939215151126) (lf 3293443)) (node (node (lf 84122774184073) (lf 8486484164185122619456) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680279) (lf 16443621486) (lf 34638307680279) (lf 34638307680279)) (lf 6376054815) (lf 3424567)) (node (node (lf 10805829783) (lf 1130491476527284232) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 7969786166841337839658) (lf 14161584323) (lf 14161584323)) (lf 1108016365720846534) (lf 3408255))) (node (node (node (lf 1206988890464952324) (lf 109962706092076) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 15503581351) (lf 1130496975293464602) (lf 15503581351) (lf 15503581351)) (lf 7449731147) (lf 991351)) (node (node (lf 10182836929063844724740) (lf 109964048269376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040583343) (lf 1130534359763107882) (lf 16040583343) (lf 16040583343)) (lf 1777753) (lf 3293453)) (node (node (lf 7969714099905612644488) (lf 125358687682646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 8191327221019652587528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288929) (lf 3424585)) (node (node (lf 87045020344130017658339344) (lf 1103503963624030216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 122059079008326) (lf 15369543813) (lf 15369543813)) (lf 15906726117) (lf 1245208)))) (node (node (node (node (lf 1335429) (lf 8855491081263790243864) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624741008) (lf 1130512367516958732) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1035945575865450695) (lf 110620845065368920025317422)) (node (node (lf 1695919) (lf 119858847760436) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 1130514567882424352) (lf 129204227498147) (lf 129204227498147)) (lf 1974473) (lf 2056411)) (node (node (lf 10256777044239291965458) (lf 2031736) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 132504104607917) (lf 1103490773510832196) (lf 132504104607917) (lf 132504104607917)) (lf 1117015867454570696) (lf 3211553)) (node (node (lf 15944730714125) (lf 136354877866086) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 130851816718356) (lf 35738356211743) (lf 35738356211743)) (lf 15772475619) (lf 3359079))) (node (node (node (lf 9463472261) (lf 8043645193033766928412) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1103490770289606676) (lf 1351717) (lf 1351717)) (lf 119310502109321) (lf 24696987696)) (node (node (lf 11879587985) (lf 109963377180726) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 1130512369127571492) (lf 95119232770189) (lf 95119232770189)) (lf 14430134467) (lf 17249018081)) (node (node (lf 13745439023113) (lf 136354877866086) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140480991253) (lf 16443326538) (lf 29140480991253) (lf 29140480991253)) (lf 745501) (lf 3391789)) (node (node (lf 1302559) (lf 9150666049822886068324) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 104464342564896) (lf 12953575585) (lf 12953575585)) (lf 1892455) (lf 3375481))) (node (node (node (lf 1188989885118226436) (lf 105564659515436) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 125906229436549) (lf 1130512368188047382) (lf 125906229436549) (lf 125906229436549)) (lf 129207314768067) (lf 2023603)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 16845684774) (lf 4228243495) (lf 4228243495)) (lf 119311441748119) (lf 3514795)) (node (node (lf 10805780631) (lf 8855464081656258527296) (lf 10805780631) (lf 10805780631)) (node (lf 11437260579116744491030) (lf 7969660047360073564168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123710025162911) (lf 3375425)) (node (node (lf 12819095707) (lf 1130496974085505032) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 7969849220534656024624) (lf 15235342531) (lf 15235342531)) (lf 1108016365720617126) (lf 85772107743256))) (node (node (node (lf 95118293049477) (lf 126455380754476) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368229) (lf 1130512368456482842) (lf 1368229) (lf 1368229)) (lf 1695947) (lf 974935)) (node (node (lf 99516339626117) (lf 123158187999296) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416605713) (lf 1130512369932877872) (lf 35737416605713) (lf 35737416605713)) (lf 66526426882121) (lf 3260687)) (node (node (lf 1270031589472165906) (lf 136353804124246) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2039991) (lf 7969714092754625363980) (lf 2039991) (lf 2039991)) (lf 17248821471) (lf 3277139)) (node (node (lf 88521357631641) (lf 1130534357481406472) (lf 88521357631641) (lf 88521357631641)) (lf 56630687899719) (lf 1974509) (lf 136349643374616)))) (node (node (node (node (lf 1597603) (lf 8855211860285916020764) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1130525561656688652) (lf 6644080675) (lf 6644080675)) (lf 40136939708425) (lf 131407411994831)) (node (node (lf 2214731789) (lf 105565196386356) (lf 2214731789) (lf 2214731789)) (node (lf 128654538801323) (lf 16442982432) (lf 128654538801323) (lf 128654538801323)) (lf 1974417) (lf 2105589)) (node (node (lf 118208171548823) (lf 131955757547606) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497320592) (lf 16443277380) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1117015867454455960) (lf 3195173)) (node (node (lf 2214830093) (lf 8634058128869695373398) (lf 2214830093) (lf 2214830093)) (node (lf 864796144030826654) (lf 7969714098252183502870) (lf 864796144030826654) (lf 864796144030826654)) (lf 15772442787) (lf 3457387))) (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1130525562193559572) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 58829979639883) (lf 974899)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 16443015204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 981902380672499858) (lf 1157561459784024256)) (node (node (lf 48929945346057) (lf 117660629778496) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058227) (lf 1130525566756962392) (lf 12685058227) (lf 12685058227)) (lf 6510338139) (lf 3260721)) (node (node (lf 6375612447) (lf 1103458883646619656) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7969786163542802956324) (lf 1597507) (lf 1597507)) (lf 13208400242012121219110) (lf 3473785))) (node (node (node (lf 13490004101) (lf 125355869110316) (lf 13490004101) (lf 13490004101)) (node (lf 1324087980348203042) (lf 1130525562327777302) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 13624713357) (lf 1859795)) (node (node (lf 29138736029715) (lf 8043744286519220420662) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 1130507971483648042) (lf 11879702695) (lf 11879702695)) (lf 119311441649815) (lf 3211529)) (node (node (lf 14563877015) (lf 8855491103254022799424) (lf 14563877015) (lf 14563877015)) (node (lf 11437512784544503480342) (lf 7010483398720960593928) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1008928926708973726) (lf 3522881)) (node (node (lf 14966841503) (lf 1130507969201946632) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715075) (lf 108864402407486) (lf 55530236715075) (lf 55530236715075)) (lf 1630363545429098570) (lf 94568200896536))) (node (node (node (lf 774704907479523460) (lf 8043744281021662281772) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879620745) (lf 16442933274) (lf 11879620745) (lf 11879620745)) (lf 13893198023) (lf 16712130791)) (node (node (lf 810731505810817156) (lf 131954281152576) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11215908654132681342992) (lf 1130525564072607792) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332287234073) (lf 3211543)) (node (node (lf 87421711769747) (lf 131956025983066) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581209) (lf 104463000387596) (lf 1581209) (lf 1581209)) (lf 17248821409) (lf 3211609)) (node (node (lf 123705863954585) (lf 1130488178260787212) (lf 123705863954585) (lf 123705863954585)) (lf 12027736550504854519879) (lf 1941677) (lf 117657945423896))))) (node (node (node (node (node (lf 286725) (lf 128653061865496) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 1130494775330652172) (lf 106113677893777) (lf 106113677893777)) (lf 127008023060679) (lf 62129856897103)) (node (node (lf 647215) (lf 8634112148975479734316) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 1130496975696117792) (lf 58827026571307) (lf 58827026571307)) (lf 16040845519) (lf 2039929)) (node (node (lf 47832447000599) (lf 1753174) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124835161333661712) (lf 1130512370872401982) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 12691900403601495359512) (lf 3490073)) (node (node (lf 119857371906203) (lf 136354475212896) (lf 119857371906203) (lf 119857371906203)) (node (lf 12953559213) (lf 7969714097152671875092) (lf 12953559213) (lf 12953559213)) (lf 7181492323) (lf 3375457))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 1130488178797658132) (lf 11476967587) (lf 11476967587)) (lf 1477229061188648968) (lf 1080995317913600174)) (node (node (lf 9731940489) (lf 123157382692916) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131661) (lf 1130496975964553252) (lf 26941055131661) (lf 26941055131661)) (lf 1080987069697294480) (lf 1153058959936815292)) (node (node (lf 819742003801809042) (lf 125359358771296) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3691405347) (lf 1103503967784779846) (lf 3691405347) (lf 3691405347)) (lf 52232909840411) (lf 3260711)) (node (node (lf 86322065875085) (lf 9150639020528540401750) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015575691422) (lf 108861718052886) (lf 105015575691422) (lf 105015575691422)) (lf 1603336999258325028) (lf 3457393))) (node (node (node (lf 13221798021) (lf 128653330300956) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1130491477466808342) (lf 125905692565667) (lf 125905692565667)) (lf 12175328519692063694914) (lf 2056437)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 1130507971215212582) (lf 3288719403) (lf 3288719403)) (lf 52232641470535) (lf 3227907)) (node (node (lf 10330573015638421454868) (lf 131954281152576) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148056213) (lf 16443490398) (lf 12148056213) (lf 12148056213)) (lf 6376087631) (lf 3522869)) (node (node (lf 6375596055) (lf 1130485978969063432) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 8191327237512327004198) (lf 5570617411) (lf 5570617411)) (lf 135805726941351) (lf 3416479))) (node (node (node (lf 24740152582149) (lf 8043645201829859950636) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282290339) (lf 1130491477735243802) (lf 12282290339) (lf 12282290339)) (lf 1695823) (lf 2007269)) (node (node (lf 29139004465157) (lf 8634058111277509328950) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 1130525563669954602) (lf 16040452267) (lf 16040452267)) (lf 9076770979996205891734) (lf 3195149)) (node (node (lf 119307817394313) (lf 136352864600136) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282290327) (lf 104462731952136) (lf 12282290327) (lf 12282290327)) (lf 6510338137) (lf 3211591)) (node (node (lf 53330676293661) (lf 1103492968507588616) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 108864805060676) (lf 15369543875) (lf 15369543875)) (lf 9224444023324234301610) (lf 100065759117336)))) (node (node (node (node (lf 548899) (lf 8265105198911463276568) (lf 548899) (lf 548899)) (node (lf 7084274890716363292816) (lf 1130500272888872972) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 963883583378350274) (lf 7449960527)) (node (node (lf 1695889) (lf 9150404814656219037748) (lf 1695889) (lf 1695889)) (node (lf 1342130966160039970) (lf 1103490771094913056) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 15101190345) (lf 25233924184)) (node (node (lf 84023517546408279848181778) (lf 1884262) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953460909) (lf 16443228222) (lf 12953460909) (lf 12953460909)) (lf 136903762043081) (lf 3277083)) (node (node (lf 18143888236565) (lf 136354743648356) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 104463537258516) (lf 12684992669) (lf 12684992669)) (lf 15772459235) (lf 3391845))) (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 1130496974890811412) (lf 12013887651) (lf 12013887651)) (lf 119310502125705) (lf 24696987758)) (node (node (lf 10805715081) (lf 136351522422836) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 1103489671851704356) (lf 97318390292645) (lf 97318390292645)) (lf 6107586579) (lf 210014640521278)) (node (node (lf 963870386419851410) (lf 131956697071716) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282388627) (lf 1130534361642156102) (lf 12282388627) (lf 12282388627)) (lf 1126021967331803290) (lf 3244331)) (node (node (lf 846764701413228684) (lf 8855473103149164445786) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028256) (lf 8191210137324945391642) (lf 175926223028256) (lf 175926223028256)) (lf 1099008066820260004) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148056197) (lf 1130500273559961622) (lf 12148056197) (lf 12148056197)) (lf 15772246211) (lf 2056439)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 1130522264866586662) (lf 3154468903) (lf 3154468903)) (lf 103367511405016791359471638) (lf 3318163)) (node (node (lf 10268893333) (lf 8634058116775067467840) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 16846274670) (lf 30239992635415) (lf 30239992635415)) (lf 105784551419033653416149022) (lf 3522871)) (node (node (lf 12819112095) (lf 1103472077786349576) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 7969849217236121141290) (lf 15235326147) (lf 15235326147)) (lf 1108016365720846502) (lf 3441023))) (node (node (node (lf 1206988891270258692) (lf 117659287601196) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15503646887) (lf 1130500273828397082) (lf 15503646887) (lf 15503646887)) (lf 6375989319) (lf 8121147495)) (node (node (lf 86321931657363) (lf 1572928) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 1130507971886301232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 53332287348809) (lf 3162383)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (node (lf 1499317) (lf 118756383326216) (lf 1499317) (lf 1499317)) (lf 1585320401457315872) (lf 3457353)) (node (node (lf 87046200935750735069642768) (lf 1130525561388253192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 122060286967896) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941739) (lf 119856968712216)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1103492968776024076) (lf 1335331) (lf 1335331)) (lf 1035945575865442498) (lf 132507192090855)) (node (node (lf 113261375897744) (lf 126455917625396) (lf 113261375897744) (lf 113261375897744)) (node (lf 129204361715875) (lf 1103500666699710496) (lf 129204361715875) (lf 129204361715875)) (lf 1646737) (lf 2105595)) (node (node (lf 87421443301523) (lf 119861129461846) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460881) (lf 1130512371275055172) (lf 12953460881) (lf 12953460881)) (lf 1008925627905540248) (lf 3244321)) (node (node (lf 1946378253) (lf 131957099724906) (lf 1946378253) (lf 1946378253)) (node (lf 4362592311) (lf 7010456384819777716246) (lf 4362592311) (lf 4362592311)) (lf 15504007363) (lf 3408231))) (node (node (node (lf 10000343173) (lf 8633941003393546321948) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 1130512368053829652) (lf 55528894275619) (lf 55528894275619)) (lf 14564270217) (lf 17248952559)) (node (node (lf 1319057) (lf 1490998) (lf 1319057) (lf 1319057)) (node (lf 97318390243469) (lf 1130514568150859812) (lf 97318390243469) (lf 97318390243469)) (lf 14430134419) (lf 17248952545)) (node (node (lf 48929945346069) (lf 131957099724906) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347856932) (lf 16845979722) (lf 169328347856932) (lf 169328347856932)) (lf 794653) (lf 3178801)) (node (node (lf 2214846491) (lf 9150639029324633423974) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 8191327234213792120864) (lf 106115691323553) (lf 106115691323553)) (lf 61029808365607) (lf 3408249))) (node (node (node (lf 1188989885655097348) (lf 109962706092076) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8412526040113556504708) (lf 1130514567211335702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1053962173398212802) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 128655075131446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 1130534359494672422) (lf 7449468967) (lf 7449468967)) (lf 122610110881991) (lf 3547567)) (node (node (lf 119307817394327) (lf 9150611986836148224064) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437512784544503578662) (lf 7010438362724686807048) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610245099727) (lf 3408193)) (node (node (lf 14966579355) (lf 1103478674856214536) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 104465416306736) (lf 15235375299) (lf 15235375299)) (lf 9076870067985174806694) (lf 8412417942723020161048))) (node (node (node (lf 10537246853) (lf 128654404042796) (lf 10537246853) (lf 10537246853)) (node (lf 1450151) (lf 1130514567479771162) (lf 1450151) (lf 1450151)) (lf 1695943) (lf 974903)) (node (node (lf 6641530511650192507012) (lf 125357211287616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 1130514568956166192) (lf 62126769446957) (lf 62126769446957)) (lf 48934106505241) (lf 3293455)) (node (node (lf 10404368998033204142098) (lf 123159932829786) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1581237) (lf 7969732107153134878732) (lf 1581237) (lf 1581237)) (lf 15101321377) (lf 3424599)) (node (node (lf 106113677910173) (lf 1130484879725854732) (lf 106113677910173) (lf 106113677910173)) (lf 12027664488512367419458) (lf 16175177901) (lf 105563317338136)))) (node (node (node (node (lf 106663500726404) (lf 98966515908636) (lf 106663500726404) (lf 106663500726404)) (node (lf 2886000675) (lf 16442818572) (lf 2886000675) (lf 2886000675)) (lf 48933166964745) (lf 131407411994799)) (node (node (lf 3288473613) (lf 8855301945472603127860) (lf 3288473613) (lf 3288473613)) (node (lf 128654404575394) (lf 16845635616) (lf 128654404575394) (lf 128654404575394)) (lf 16175079625) (lf 2105533)) (node (node (lf 118209782161559) (lf 123159932829786) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 1130534361507938372) (lf 1466419) (lf 1466419)) (lf 6376087635) (lf 3227941)) (node (node (lf 1946329101) (lf 9150566962934502342742) (lf 1946329101) (lf 1946329101)) (node (lf 105565935550638) (lf 7969732112650693017622) (lf 105565935550638) (lf 105565935550638)) (lf 8634112179769926238370) (lf 3244399))) (node (node (node (lf 11074117765) (lf 119857237147676) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 16442884116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 58829979607107) (lf 811059)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486540) (lf 16845668388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1761367) (lf 3162371)) (node (node (lf 18143619751945) (lf 119859653066816) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170917) (lf 16443441240) (lf 12148170917) (lf 12148170917)) (lf 6510338135) (lf 3309873)) (node (node (lf 2080595991) (lf 1130480481410842632) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7969849213937586257956) (lf 4765294659) (lf 4765294659)) (lf 131407143526599) (lf 3506553))) (node (node (node (lf 10268844169) (lf 126455380754476) (lf 10268844169) (lf 10268844169)) (node (lf 1324114368627269666) (lf 16442900502) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1941701) (lf 1859763)) (node (node (lf 29139004465171) (lf 8265105215404137693238) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 1130511270018580522) (lf 12819243183) (lf 12819243183)) (lf 122609976533143) (lf 3227913)) (node (node (lf 10268876937) (lf 117661166649416) (lf 10268876937) (lf 10268876937)) (node (lf 12282388631) (lf 7969714090555602108424) (lf 12282388631) (lf 12282388631)) (lf 1008928926708908190) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 1103489669972656136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530236715013) (lf 111063425695806) (lf 55530236715013) (lf 55530236715013)) (lf 1630363545429098538) (lf 8855211858086892765208))) (node (node (node (lf 253969) (lf 8855401020266358947884) (lf 253969) (lf 253969)) (node (lf 1351817) (lf 16845586458) (lf 1351817) (lf 1351817)) (lf 14966972619) (lf 16712130775)) (node (node (lf 810733704834072708) (lf 136352327729216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11216124835161333678124) (lf 16443113520) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 66526963769369) (lf 3227927)) (node (node (lf 120407194837147) (lf 136354072559706) (lf 120407194837147) (lf 120407194837147)) (node (lf 2040001) (lf 8191327223218675843084) (lf 2040001) (lf 2040001)) (lf 1153045214564909216) (lf 3227993)) (node (node (lf 123708011454623) (lf 1103469879031496716) (lf 123708011454623) (lf 123708011454623)) (lf 12027736550504854511682) (lf 1957999) (lf 119856968712216))))) (node (node (node (node (node (lf 548869) (lf 131951596797976) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 1103475376589717516) (lf 123705863938193) (lf 123705863938193)) (lf 118211393151171) (lf 7584211023)) (node (node (lf 1216014783430770704) (lf 8855491092258906521644) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1342097980676988962) (lf 1130500274231050272) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1695945) (lf 206716307161176)) (node (node (lf 47832446984211) (lf 1785946) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702701) (lf 1130514569895690302) (lf 11879702701) (lf 11879702701)) (lf 123709622509769) (lf 3162395)) (node (node (lf 119857237680274) (lf 126459138850916) (lf 119857237680274) (lf 119857237680274)) (node (lf 12953559197) (lf 87970862596116) (lf 12953559197) (lf 12953559197)) (lf 6913024067) (lf 3514795))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1130491477332590612) (lf 11476983971) (lf 11476983971)) (lf 13490512069) (lf 1080995317645164718)) (node (node (lf 10805715085) (lf 125356405981236) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 1103478676735262756) (lf 24741897609229) (lf 24741897609229)) (lf 1728595) (lf 7449862207)) (node (node (lf 963857191877664914) (lf 128657893703776) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12148170915) (lf 1130525565549002822) (lf 12148170915) (lf 12148170915)) (lf 122610245066907) (lf 3309863)) (node (node (lf 88521223348365) (lf 8634085152666482901082) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 8191327228716233981974) (lf 1581121) (lf 1581121)) (lf 195719848296484) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 1130493676490096662) (lf 12148121765) (lf 12148121765)) (lf 14698537163) (lf 2007267)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 1130511269750145062) (lf 3288719399) (lf 3288719399)) (lf 52232641470487) (lf 3252619)) (node (node (lf 10330573011789929414664) (lf 136352327729216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9002857884217955877012) (lf 16846143582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6376087583) (lf 3359031)) (node (node (lf 6375858207) (lf 1130488177992351752) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 118758396592166) (lf 13356277955) (lf 13356277955)) (lf 131407143297191) (lf 3359103))) (node (node (node (lf 9887652997286160605188) (lf 8412580083304722071596) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15503515811) (lf 1130493676758532122) (lf 15503515811) (lf 15503515811)) (lf 5302214727) (lf 2007221)) (node (node (lf 83417800140907063963435012) (lf 9150611981338590085174) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 16443064362) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061472918) (lf 3244301)) (node (node (lf 14563942553) (lf 119861129461846) (lf 14563942553) (lf 14563942553)) (node (lf 16577388695) (lf 107761266884616) (lf 16577388695) (lf 16577388695)) (lf 6510338081) (lf 3227975)) (node (node (lf 35736342700049) (lf 1130514566271811592) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369576645) (lf 118760409858116) (lf 15369576645) (lf 15369576645)) (lf 9224435015574619766954) (lf 100065759117336)))) (node (node (node (node (lf 1161964990027153412) (lf 8265123213309972791320) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8264866511433774596240) (lf 1130507969470382092) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1035941177416278210) (lf 7449927759)) (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 1130512368859136032) (lf 96218878664867) (lf 96218878664867)) (lf 16174932169) (lf 1153058410315284696)) (node (node (lf 10256777044238889312274) (lf 1917034) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11879686289) (lf 16845881406) (lf 11879686289) (lf 11879686289)) (lf 119311441666201) (lf 3293467)) (node (node (lf 18143888236557) (lf 128658296356966) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 108861583835156) (lf 1564735) (lf 1564735)) (lf 15369789635) (lf 3457381))) (node (node (node (lf 4630683653) (lf 7379562406379015110684) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 1130500273425743892) (lf 15235113123) (lf 15235113123)) (lf 14564270277) (lf 202317723713584)) (node (node (lf 11879456905) (lf 8855401024664405458996) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 1130511269615927332) (lf 97318390292621) (lf 97318390292621)) (lf 12470404365078690807826) (lf 210014103650366)) (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (node (lf 819754100241744018) (lf 1130522267282505802) (lf 819754100241744018) (lf 819754100241744018)) (lf 1126020317460381850) (lf 3260715)) (node (node (lf 846763051944411276) (lf 8855491117547673960538) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926222913568) (lf 8191327230915257237530) (lf 175926222913568) (lf 175926222913568)) (lf 9003074083391570215076) (lf 3539315))) (node (node (node (lf 1188963496839159812) (lf 8043600165833586163756) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15369412773) (lf 1130507970141470742) (lf 15369412773) (lf 15369412773)) (lf 15772377291) (lf 2023651)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 1130525563401519142) (lf 4228243499) (lf 4228243499)) (lf 122610110882003) (lf 3449251)) (node (node (lf 119307280507029) (lf 8855419045659984740416) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 7969624018563054534664) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195735) (lf 3211583)) (node (node (lf 14966595743) (lf 1130493675550572552) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 104465013653546) (lf 13624729795) (lf 13624729795)) (lf 1071983720075411622) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 119858310889516) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981531652258) (lf 1130507970409906202) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 7449731143) (lf 8121147447)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 1130511270421233712) (lf 1450033) (lf 1450033)) (lf 66526963769431) (lf 3211535)) (node (node (lf 50029859676187) (lf 128657222615126) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581239) (lf 81373255860236) (lf 1581239) (lf 1581239)) (lf 15101321433) (lf 3539273)) (node (node (lf 87046201075363972919820304) (lf 16442785800) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 130856380121176) (lf 1630279) (lf 1630279)) (lf 15906726061) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 7379472334386467536924) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1130514566540247052) (lf 2617548835) (lf 2617548835)) (lf 1646665) (lf 132507192090799)) (node (node (lf 1187857) (lf 128654940913716) (lf 1187857) (lf 1187857)) (node (lf 95669055742114) (lf 1130522264463933472) (lf 95669055742114) (lf 95669055742114)) (lf 1974497) (lf 2056429)) (node (node (lf 100615582834835) (lf 125358687682646) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174817457) (lf 1130522266879852612) (lf 16174817457) (lf 16174817457)) (lf 1117015867454570648) (lf 3277089)) (node (node (lf 18143888187405) (lf 136355146301546) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 8191048005539336503318) (lf 4362592303) (lf 4362592303)) (lf 15504007331) (lf 3457383))) (node (node (node (lf 11074084997) (lf 109961632350236) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 1130514567077117972) (lf 29140078338053) (lf 29140078338053)) (lf 972888033719779464) (lf 16175194289)) (node (node (lf 1450129) (lf 117659958689846) (lf 1450129) (lf 1450129)) (node (lf 6936768500368374268044) (lf 1103500666968145956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14698569923) (lf 17248952513)) (node (node (lf 18143619768329) (lf 136355146301546) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856916) (lf 1130534361910591562) (lf 169328347856916) (lf 169328347856916)) (lf 1826911) (lf 3211569)) (node (node (lf 2214846487) (lf 9150666050922397696102) (lf 2214846487) (lf 2214846487)) (node (lf 12953460897) (lf 118757993938976) (lf 12953460897) (lf 12953460897)) (lf 61029808136231) (lf 3424633))) (node (node (node (lf 1188989885655154697) (lf 1409068) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1368103) (lf 1103500666028621846) (lf 1368103) (lf 1368103)) (lf 1663173) (lf 2056403)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1103478677137915946) (lf 7449600047) (lf 7449600047)) (lf 122610110881943) (lf 3383707)) (node (node (lf 10268893321) (lf 8634112159970596012096) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578646) (lf 7969669054559328321544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610245099679) (lf 3440961)) (node (node (lf 12819095703) (lf 1130500272620437512) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8191327243009885143088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1925227) (lf 8486204919017992585240))) (node (node (node (lf 11610988677) (lf 131952938975276) (lf 11610988677) (lf 11610988677)) (node (lf 1368201) (lf 1130522264061280282) (lf 1368201) (lf 1368201)) (lf 1827023) (lf 7986798647)) (node (node (lf 702645114753925252) (lf 126456722931776) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62125695672337) (lf 1103500667773452336) (lf 62125695672337) (lf 62125695672337)) (lf 66526426882073) (lf 3195157)) (node (node (lf 1270064574955225115) (lf 125358956118106) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1482905) (lf 7969759128750899150860) (lf 1482905) (lf 1482905)) (lf 17248821465) (lf 3490135)) (node (node (lf 123705863954589) (lf 1130485979237498892) (lf 123705863954589) (lf 123705863954589)) (lf 12027736546106405347394) (lf 1941733) (lf 8043645190834743672856)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 16845471756) (lf 3422871587) (lf 3422871587)) (lf 48933166948361) (lf 1080995317913796814)) (node (node (lf 2214731785) (lf 109963242962996) (lf 2214731785) (lf 2214731785)) (node (lf 128654538793122) (lf 1130534359092019232) (lf 128654538793122) (lf 128654538793122)) (lf 15101141137) (lf 2007277)) (node (node (lf 100615985488019) (lf 126458467762266) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 1130514570432561222) (lf 3691421747) (lf 3691421747)) (lf 6376087627) (lf 3162407)) (node (node (lf 88521223397525) (lf 9150593984532266614870) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550622) (lf 7969849206241004863510) (lf 105565935550622) (lf 105565935550622)) (lf 1876069) (lf 3285391))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 16845537300) (lf 11611185315) (lf 11611185315)) (lf 1486237360290619458) (lf 679987)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (node (lf 8707709974640019669132) (lf 1130534359360454692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232775721031) (lf 3187075)) (node (node (lf 48930482233365) (lf 123158187999296) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170901) (lf 16846094424) (lf 12148170901) (lf 12148170901)) (lf 6510338127) (lf 3375413)) (node (node (lf 4228112411) (lf 1103463281693196296) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 104464611000356) (lf 5033730115) (lf 5033730115)) (lf 131407143526567) (lf 3539321))) (node (node (node (lf 13490135177) (lf 128654404042796) (lf 13490135177) (lf 13490135177)) (node (lf 1324114369164140578) (lf 16845553686) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 1613965) (lf 1728691)) (node (node (lf 15944596496389) (lf 9150548930943806783542) (lf 15944596496389) (lf 15944596496389)) (node (lf 16040468655) (lf 1130512369530224682) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061571270) (lf 3260681)) (node (node (lf 119307280490633) (lf 119860189937736) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292327) (lf 7969732104954111623176) (lf 12819292327) (lf 12819292327)) (lf 1008928926440472734) (lf 3178821)) (node (node (lf 1318945) (lf 1130511267736879112) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 8191327250706466537534) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 131407411765419) (lf 9150359763266782461976))) (node (node (node (lf 385041) (lf 9150548925446248644652) (lf 385041) (lf 385041)) (node (lf 1450121) (lf 1130534358689366042) (lf 1450121) (lf 1450121)) (lf 16040714443) (lf 16577781975)) (node (node (lf 810733705035423876) (lf 1638472) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11216124826914795126800) (lf 16845766704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526426767385) (lf 3277079)) (node (node (lf 120407060603027) (lf 125359358771296) (lf 120407060603027) (lf 120407060603027)) (node (lf 2039961) (lf 118756651761676) (lf 2039961) (lf 2039961)) (lf 1859683) (lf 3277145)) (node (node (lf 88521223381137) (lf 1130491476795719692) (lf 88521223381137) (lf 88521223381137)) (lf 127007083520195) (lf 62129856929895) (lf 123155503644696))))) (node (node (node (node (node (lf 286739) (lf 136349643374616) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 1130496974353940492) (lf 123708011454621) (lf 123708011454621)) (lf 127008023044291) (lf 7584210991)) (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 1130507970812559392) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1843407) (lf 25233924214)) (node (node (lf 10256632915856673923090) (lf 1835104) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12953460911) (lf 1130522266477199422) (lf 12953460911) (lf 12953460911)) (lf 136904298930391) (lf 3195163)) (node (node (lf 119857371898002) (lf 128658162139236) (lf 119857371898002) (lf 119857371898002)) (node (lf 12685058221) (lf 7010555462912068419604) (lf 12685058221) (lf 12685058221)) (lf 6913024035) (lf 3539297))) (node (node (node (lf 1409392645) (lf 1277980) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 1130493676355878932) (lf 12013854883) (lf 12013854883)) (lf 14564270279) (lf 1076488969238724782)) (node (node (lf 11879456909) (lf 126455917625396) (lf 11879456909) (lf 11879456909)) (node (lf 26941055082509) (lf 1130500274499485732) (lf 26941055082509) (lf 26941055082509)) (lf 5839151171) (lf 210014640652382)) (node (node (lf 963870386017198226) (lf 136354475212896) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12148170899) (lf 16443293766) (lf 12148170899) (lf 12148170899)) (lf 1126021967331868874) (lf 3162411)) (node (node (lf 720662262378037388) (lf 9150593986731289870426) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 118757322850326) (lf 35738356162593) (lf 35738356162593)) (lf 125909316706469) (lf 3539313))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 1130494776001740822) (lf 11611185285) (lf 11611185285)) (lf 15772278987) (lf 2007251)) (node (node (lf 14161191059) (lf 7896107283534492270646) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 1130512369261789222) (lf 4228259887) (lf 4228259887)) (lf 52232641372183) (lf 3260675)) (node (node (lf 10330573015638421454856) (lf 8043744292016778559552) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1499191) (lf 1130534363252768862) (lf 1499191) (lf 1499191)) (lf 6376054863) (lf 3408183)) (node (node (lf 10805829787) (lf 1103469878763061256) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 122056931524646) (lf 13624713411) (lf 13624713411)) (lf 135805189808295) (lf 3383707))) (node (node (node (lf 1206980094371930116) (lf 8855301941074556616748) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12282355879) (lf 1130494776270176282) (lf 12282355879) (lf 12282355879)) (lf 6375989323) (lf 2023543)) (node (node (lf 10182728842672787832836) (lf 9150639002936354357302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040452263) (lf 16845717546) (lf 16040452263) (lf 16040452263)) (lf 9076798001593970114710) (lf 3260685)) (node (node (lf 14563877001) (lf 123159664394326) (lf 14563877001) (lf 14563877001)) (node (lf 105015642742935) (lf 108860778528776) (lf 105015642742935) (lf 105015642742935)) (lf 53332690018337) (lf 3293511)) (node (node (lf 53330676293657) (lf 1130522262853320712) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495621) (lf 118760544075846) (lf 13490495621) (lf 13490495621)) (lf 16175177963) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 8855464059666025971736) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 1103490769752735756) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1035945575462789314) (lf 7449927727)) (node (node (lf 1695903) (lf 1474612) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 1103492970118201376) (lf 129204361732267) (lf 129204361732267)) (lf 1843401) (lf 2056427)) (node (node (lf 10256777044239291973655) (lf 1966192) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16174686381) (lf 1130534361105285182) (lf 16174686381) (lf 16174686381)) (lf 136904298930377) (lf 3178785)) (node (node (lf 2214830107) (lf 131956831289446) (lf 2214830107) (lf 2214830107)) (node (lf 35738356211759) (lf 118757188632596) (lf 35738356211759) (lf 35738356211759)) (lf 15369789603) (lf 3539301))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1130507970007253012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13490495625) (lf 202317723713584)) (node (node (lf 1187977) (lf 105565330604086) (lf 1187977) (lf 1187977)) (node (lf 103915460059301) (lf 1103490771363348516) (lf 103915460059301) (lf 103915460059301)) (lf 14698602707) (lf 17249018097)) (node (node (lf 18143619768341) (lf 131956831289446) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 1130525565817438282) (lf 1482805) (lf 1482805)) (lf 794715) (lf 3309867)) (node (node (lf 846764701413179532) (lf 9150639028225121796196) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575601) (lf 7969732118148251156512) (lf 12953575601) (lf 12953575601)) (lf 1099008066820014244) (lf 3252619))) (node (node (node (lf 9740205143287027277828) (lf 9150404810258172526636) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15369281669) (lf 1103490770423824406) (lf 15369281669) (lf 15369281669)) (lf 129207314800843) (lf 2023635)) (node (node (lf 12013756563) (lf 125356540198966) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 16443031590) (lf 7449468971) (lf 7449468971)) (lf 119311441748167) (lf 3482023)) (node (node (lf 88520954929289) (lf 8486511185782886891584) (lf 88520954929289) (lf 88520954929289)) (node (lf 65425170161687) (lf 7010429355525432049672) (lf 65425170161687) (lf 65425170161687)) (lf 123710025162959) (lf 3244351)) (node (node (lf 10671579287) (lf 1130494775062216712) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 8191327239711350259754) (lf 14161600707) (lf 14161600707)) (lf 1108012517094375590) (lf 3539327))) (node (node (node (lf 10537279629) (lf 123156845821996) (lf 10537279629) (lf 10537279629)) (node (lf 11879637157) (lf 1130511268944838682) (lf 11879637157) (lf 11879637157)) (lf 7449862223) (lf 974951)) (node (node (lf 86321931657349) (lf 119859653066816) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416622125) (lf 1103490772168654896) (lf 35737416622125) (lf 35737416622125)) (lf 53332287348761) (lf 3244303)) (node (node (lf 50029725442067) (lf 131955757547606) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499289) (lf 7969669056758351577100) (lf 1499289) (lf 1499289)) (lf 123710025179297) (lf 3195211)) (node (node (lf 87046201075363972919787536) (lf 16845438984) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151028807) (lf 130856782774366) (lf 56630151028807) (lf 56630151028807)) (lf 16175177957) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1103503963892465676) (lf 2885984291) (lf 2885984291)) (lf 48933166964805) (lf 132507192058063)) (node (node (lf 1140957193) (lf 131953475846196) (lf 1140957193) (lf 1140957193)) (node (lf 1053937981860438178) (lf 1130525562998865952) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1843345) (lf 2056381)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686353) (lf 1130525565414785092) (lf 16174686353) (lf 16174686353)) (lf 1117012018962432152) (lf 3178789)) (node (node (lf 2214830101) (lf 136355548954736) (lf 2214830101) (lf 2214830101)) (node (lf 11732417495893667069982) (lf 7010483406417541988374) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15772442819) (lf 3391851))) (node (node (node (lf 13221568645) (lf 8043681221830785957916) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 1103500665894404116) (lf 55528894341157) (lf 55528894341157)) (lf 1663051) (lf 1153054011731837104)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 1130525563267301412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698569875) (lf 17248821441)) (node (node (lf 48930482233367) (lf 109964048269376) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 1103503968992739416) (lf 169328347742228) (lf 169328347742228)) (lf 53332690034775) (lf 3244337)) (node (node (lf 4228128799) (lf 9150666053121420951658) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 7969759141945038684196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13208400242012121219142) (lf 3449251))) (node (node (node (lf 10268778629) (lf 119858310889516) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137507) (lf 1130522263792844822) (lf 56628540137507) (lf 56628540137507)) (lf 1663117) (lf 2056371)) (node (node (lf 15944596496403) (lf 136351656640566) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702699) (lf 1130500274902138922) (lf 11879702699) (lf 11879702699)) (lf 135804250415303) (lf 3178761)) (node (node (lf 119307280507017) (lf 8855473088855513284672) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437512780695877238806) (lf 82472499068936) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1008928926708973774) (lf 3473729)) (node (node (lf 14966579351) (lf 1103486371437723656) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 107764890763326) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 9150287705672744402968))) (node (node (node (lf 11611119757) (lf 136350985551916) (lf 11611119757) (lf 11611119757)) (node (lf 1450149) (lf 1130525562596212762) (lf 1450149) (lf 1450149)) (lf 1958095) (lf 7986667575)) (node (node (lf 810733705035423890) (lf 128655746220096) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62126769446929) (lf 1130522265537675312) (lf 62126769446929) (lf 62126769446929)) (lf 66526963769417) (lf 3162391)) (node (node (lf 1270064574955216914) (lf 126458467762266) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 2039989) (lf 7969786150348663422988) (lf 2039989) (lf 2039989)) (lf 15101272225) (lf 3178841)) (node (node (lf 106113677910169) (lf 1103466580496564236) (lf 106113677910169) (lf 106113677910169)) (lf 12027736550504451858498) (lf 15906676909) (lf 109961363914776)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 1130534357749841932) (lf 6644097059) (lf 6644097059)) (lf 12101460469257547055112) (lf 1080995317913796782)) (node (node (lf 3288473609) (lf 117659824472116) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 1130494776941264932) (lf 1417261) (lf 1417261)) (lf 16174882961) (lf 2007229)) (node (node (lf 118209782145171) (lf 128657491050586) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187619) (lf 1103500669249847366) (lf 3557187619) (lf 3557187619)) (lf 6376087579) (lf 3211559)) (node (node (lf 88521223397517) (lf 8855464093750886432854) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935485086) (lf 8191210135125922136086) (lf 105565935485086) (lf 105565935485086)) (lf 195719848542276) (lf 3375473))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 1130534358286712852) (lf 12148056227) (lf 12148056227)) (lf 1486246156383641666) (lf 1666396739890462770)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 1130496976098770982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232775720983) (lf 3195139)) (node (node (lf 48929945329673) (lf 125357211287616) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058213) (lf 1103512765085892696) (lf 12685058213) (lf 12685058213)) (lf 6510338079) (lf 3391797)) (node (node (lf 6375596059) (lf 1130484879457419272) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 7969849215037097885734) (lf 5570601027) (lf 5570601027)) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 900803498022609028) (lf 131952938975276) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1324114369164197927) (lf 1130534358420930582) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1941645) (lf 9224480056518695862450)) (node (node (lf 29139004497941) (lf 8265123229802647207990) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 1130514568553513002) (lf 11745452199) (lf 11745452199)) (lf 8191327264458147414166) (lf 3293449)) (node (node (lf 14563877013) (lf 123158724870216) (lf 14563877013) (lf 14563877013)) (node (lf 12819292311) (lf 7010555456314998652936) (lf 12819292311) (lf 12819292311)) (lf 1004422578034032798) (lf 3195205)) (node (node (lf 35736342749209) (lf 1103490769484300296) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953940559313576148996) (lf 118760007204926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9224444023324234498250) (lf 98966247473176))) (node (node (node (lf 647185) (lf 8634058105779951190060) (lf 647185) (lf 647185)) (node (lf 96768164659336) (lf 1130493677161185312) (lf 96768164659336) (lf 96768164659336)) (lf 14966972615) (lf 16577781943)) (node (node (lf 1237015) (lf 119860189937736) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 1130534360165761072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12691900407449987498056) (lf 3293463)) (node (node (lf 86871888846994) (lf 126458870415456) (lf 86871888846994) (lf 86871888846994)) (node (lf 1116998272919437464) (lf 7010438369321756573716) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 6913040483) (lf 3277151)) (node (node (lf 106113677893785) (lf 1103472078054785036) (lf 106113677893785) (lf 106113677893785)) (lf 118211393167559) (lf 7584211051) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p27094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63404280671a271bac3df86e09a2300c403c4d0f8d1e17fc4964d0d8d2e343402f814f029206a2686c6971a1700c401981ac9a1311a42368b1c9a0f1c840df86c51a0b1bbc0424d0183aa3402681c2b105313406170835f86be0e8a67fc7250f021d9a67ec25b19f7084c14e4cf98436096a67bc47519ce1a4422b8af30abe33a425d8cf595e233ce2da83c107f533c62eb8523088133be1e084c707f533a63488ce899db005414e4ceb99722a12674c4db0abd339e348868f08d211b4665caf3186a2bc2382c2e50e0a33260d88cb3873e0db41d14705969632cc38282e5193e0b3c172827106ba09d41cd83a3074a07640ea8cc919ce332c4fe89f5140231ac4dd4ce7950a2a9c4ea8c6b1495332e151809b19953326348868f08d211bc2368cc919cb30d45924cb38e0a32cc671cc7915cd338637d810699bf29c461a8a7299bb0134000810685ff0bfc0424cdb80ca0be466cc6e30f821cd266bc47101251c16138870499ab333c0424cd38f5e1bea4abc68f12b218244ab4cd18d2a1a4c31b4ccf8df633363d786ee85ff1bcc17f86cb8d961cea665c2c918e11c16172870519530d741d141a5834a319a21fc76f087d32763df86f68e0b1a5c34a82e5198e0adc5a58087036207640ea81d103962b9c1678705154e29145328a7f156e02842378ca9193a04d413a89cc995306240c580790072289a382cb4b05ca331c57382cf039607540ec81b10e0a2a145258af908de31ac13a89d498d7008c04e8135110b013443fc08518d61b5a382cb4b05ca331c3828ae7042e0b3c0e581d103b206c434b8695056e1a4434786530c960a8443f835d073609b41d282f90b921ccc61a86bd0e4e0a1c2eb8cc890ff028443f84571521220e3ce870a90ff0b3c348868f08d2175c43f82870e521b0437680850142298c2918a968e0b005463b801900221a5c34a82e5198e0adc5a586930d221a3c131826507361e8c1d183a500f2023c0d881d903aa072c0c4845304ea18dc6548705149629145208a5314b20a842eb852310fd1c163478cc90bae1c14442860111051c16234870505422aea382ca8514d6275457c8135013a1c12654cca914912ab655689cd08322ac2664c2cf15e62acc5488b2f054202842378c7099532a0c56b8a6915c62b7c05082c9017e11bc2918ca8998f1a3c112829c998b16c41fd4cc3875e33061ae839a997f0b140428c710dde0e94362839b0e420d1c12c4cbd98ea0e941a3839a997706ec0834cb9833e328a65bc7bf0e3932d63e0870699671a5c34a868f05760afc1708cae99630afc657c223053932b63df876099571f043764ca982e61c1c3608c9b8dda02121d9c1cb05b60ecc1cf4705817e1a443478c9b010a0a0c0b8891f0e0a14e435e8ca78e1e07aa64dc0bf193532960428c6b0e1d328e348818299431af436b804c993f072c1d8839e993b02fc0428c9b8dd61bb437786bd0d821b1438787070df607ac0b98537021131de0e88c5e87df028463b81e90e1e1c4c35e86c50dd61c7436d808504b6015402685b107de00945958c151635326612c8c978dfa32563ce87229927041c0268c918dee1efc36b4c8f8e2232363e086f4991710a426e4c798d1e31e2644c457143d321e37f821b04b232163658724990730d42734c818f921e5e3e1879698ff1c9463ec0850d961bca63dc69118e531e6170829898ef06c434881b3036a29f46398a5e98eb086c12c4c738192061a638c2f918df0214636c73318d71efc3754c698312062c0c68a3f143e319e01c807898cb1a44347846b08ce318e5958c3516691e8e043808907451b3e36787a298c319a436a86a898bf1a440c34bf58cd22fd21cec6550c961034207847f09c10e6e1ce808d0735317634782e90c4e023c1cf474b8c6e11dc31346d38da61d2a114c2270452197a36ac6d50f89316e33486aa98b31a2419a8c578f661cfe3e1873e8d9b1ed4366875507511b5636a87b10d1131561c486a298a707641cf80910ab9314633086af0d19313e3348688989b19cc3554c4b8ea21d163e387449893078c1d547418e820eac3668754988f1f143e3873c988b0c7419a470382060d52368c6d10e05310e330868c98831b343a48354987f1edc3a04c3d8ca619146004c3b85c20a5217bc2f703ca0eb214bc2df052d12ae2558c3987ba00343ae87bf0d751e7e353862b0f8a1f1c3cf4c378ce60e4c1a942af84460abc14a4c3588f20f342294c3385fa30c638e87bf0e6530be1c186a2985b103433e840a89bf19f426f8479081930ae23c840a985311ec2294c278cf6155a612c1650a31058e05981630866017a611c0ab0392053c1054c218906024a25cc0c70971307e326865909c130762b984750945306e058831898330b7431244e589ca193c26f45798af21a8a2b8c5710d45305e4f2852313d5305623984250ab30f1420645578ab2023c2ab4c0988e63022609c1cd0ae6304623a855a981f11cc214840c981b02bc217805e981711cc214840a981310a42514c078cda13ec3444c058bf219543238c0387161a8a600c3850d452ffe171829897fb089414a4bfb8d0e16845fcc7b30f171f0c3c54bf78caa191c2fc86a28917122c24e809297eb1a1c35487b117e71f1c3e24bf18cda1a2246dc2f30c61232611282df04d9231e46488c709ee236a464c4ed09e22322154c2f30551) (q (ReplayFast.packedGroup 6 0x2716520813513893556138827315520a8457540e5868e355414f8d5315b231ec52680e505420a945758a0d04fa27646ac81b103a6071c5848a8718d6119c2358d5b87622c126acc0a718f62934348868f030e32e400b8a87036a31ac231809308a60b746abcb0508d22c3a6a9c68f1aa5039614f868f15520ccc13d827713b22bac0728a0d05462b6437ac2230535039604f8d4918f629340d18a2f017204c468086f501c935566a581d10745354e14d8299002a023462f4abb846e2aea6a8c281076a32e45008a0b054a2a9a6a7c1c71971353613e827b14d60a845324c7b839e31ea072c691034628bc072818903060614043800f00f1068e34881a29a931a4400f8021141a28bc0d1c0c30346061262dcd4b03a2316c6a4839e9a970ba416d82869a930ebc57e4c5b83a20bb414382e91965069605281a493e704d40988a25197227ca3e2c7c70f8a316a37ac6f50f821b626a3ca690bae29ca60bcc1713893516329864b0d1e350e2e786269a8311dc0494d3b85860b1455f45458906156a181cc7905da1a3c2a2828705d2327c1af8cb3011e06c40ec86270c4618a46a0827504d6171417a839b074a0c0c39b87af0db60bd469d8a83152e2a34161846b18dd34ee57382c318de2d14235846713c234ec58e4d418d22194c325868f157e2a0456685cf0586028461a8c6f08ce2b22497c46b08ce24ba1afc1d506bd34fe0518d109a7b030c63b4c67810e319a664ccc91a7a27cc0c589f89a7b06540c68a2299932894531819113f9151668b8544997f02844fe45459a7e332469e82e9193e095463c86530c961a3c6598cbf010e023c04d80a10c4e27f42a285ce944f289c0978a449a7f332469e82e9193e31e417a8cbf85d20b1412a86530c961a3c659808f03b2189c31186290b9e0fb465f8c6f1a6e119c5714cbf85d20b14347821b197e118c31386230b6218a46198cf8999334f41748cc89a7b0bb41434d25810a32ac3944a019a4a28045034d3b8d221a3c61a83b114a2007c69cc135009934de348868f15be30d456e4d35876234ce00f80669a63292451589d11a5f04c40834d2d813e026c4dd4d25854e0a8c5514ce38e2632f63d786da92af175c56449558d221a3c234846d125f2b2461a8ac68d8b021466781108c231a4425d84c70abe2b32143c611050e2d2c38286950d26194c32586370b962ccc3478691186a3484687892e8d8302cc2bb82108d7b0a9c034443f811e0e8a1d8c6910d1e30d469242f58142027c4e4428795fa10fc050828707622a6a143c43f0c22338c10d8b4b0bae2bf416486950d261a3c1cd834718ea1c7c3608729050e0bc417a863712b110fe5a58ce30bae10fc308846915fa0b2436281b1036a06ec35e82a31536287465c8a7a8e4f1a3c4aa860112ad1af610d82870e4e1ca435e86c10e661c7c65e82f89a2f0de41b7839a8d8b0b2404286eb0dde1af436287330e4233e468b8c749a570ccc694cc570d0d338e6718ae7053e10fc3088b4b08d22bf434782e1053a327c00a821318ee34a465f80a1153534a60da81bb14c510fe21f8a5c94030a845004d018042013221fcd01087d349e56485b5163910fe21f861099b333640344d238f821b8a637cc6f05f918463828ad0887f10fc30886910d1e348c61a8b329a4b115c5084d23969634862da8b289a3f0d1c63a4d1d8d221a3c5338a730b6a30d4538461183aa31ec3088a7a9a1b1a440508c13150118465a586110bae10fc29086950d261a443478d0c9a372fcc3c44d19942233a450c4d0d8c0218dc4d6461183aa31ec21f8b4b15fa0b2438286910d1e2afc53485b515ba30d4674861115be2b8c23481bf0a46021437586ed0dde1af436086c50e661dbc3908d0d04b2345e1a3839b074a18041804d0d8d1e1a442da8add186a2b7c234879a999b02a401dc03b00f110fe0ea8c7b16962bf416487050d221a3c68b8c3519d210fc6808abf15c629a456f846f0c2207546748ae3037e33340428c710dde0e94362839b0e420d1c12f4611812a028404f809b150627443088a06999b07546748ae30a4606fc63d829f199a021404a809f013627445038d1108523432666c6ed0dde1b04362876f0e42096c3cdc00b087910fe0ea8d1719d231ec5a58afd05921c1421f879b0bae341c5338ccd1599341e10d8cf9050e1c7c3e08728999b2d2c3828afd1a2e075421f879b0bae1a4434786530c96148c4d2c5cb13511e6e0ea8ce90d1e1a4461a8c7b14e62b2459781bf043611bc65f80950142027c04d8a9113ca2854308c14f0a8b00c4214805e887f33a43478691186a31ec164829f05420a8c30882f305ea10fc5398ac9165e06fc67c846f18fd14fe6668720887f11a42eb843f1a0e14fc362872119f22b4229fc6910d1e1bbc04281bf0a7e06e42a28a65134a298c4a5803b0152081c03c443f94322b3467c845d0e3e2c5c36083bd087d18466748c7b0592346423485d70c221e6c36287211a3633e45664d1b8d2a1a4c31b86910d1e26b467c852314cd346615182a1053e1a3c3488c35059228545648ab319f200ec38f87210d821b1438386ef1a3133a623f8ce89a331a3c3488c3518f629cc16480a908e601e46748189165e11bc0df808502e2028405d8a91034a28d268bcb4b0e0a1a5434986530c96174c6878637125d341e50189f91432341c67c4d158366) (ReplayFast.packedGroup 6 0x30d42298ab107720f1c2638aad07e5365e6a88271154536266a681d1068e08846628d511b122b9a662c08f011a1a443478b05186a114c58180190772131c662826c9b1335340e381b1059a31ac54d42219aa235340b580e5038e07440d882210bae2b6454182d504e231ac5514221868e35346c482210b6233bc6ca85c504e22ac26cac27115790886047808d0d1e09b43138221157936266a88d4d038e07440d8808f011a1a3c6ca86271aa216c467785c516062a346c48adc9b2b2c3c54e8ae91b130b346354d7988320fd26a6cc7b14b933ee0e381d303a231ec0d88d791a9a290c5268a59013a0b446be80850dde1ebc390808d0d1e31d412c8cfb149135360e380471b1235346bfc09d05ea2a126a6cd79038e074c63d81b10d2235fc1688d8f198e04d45128a97018606140c48d930e4a1e046a64d93811a1a3c63a82591b2333ec5414d8f99ba1e043928259000e000c6494d899af2071c0e981b1011a1a3c6bf82d11b1e362454b813519ba1e043928c7504b233ec5714cdd8dbe1bfc66e4d8f9afe0b446bc81c70362023404e809713fa068c6b78a25150604c405c8c751b1b325c0834d899afe0b446bc81b1011e02343478d890f3a1bc4391825f0b6202143138d8b88de31926c4cd791b12360c6c5453f8a7e097a6c5c1c7153536266bc8c7b03a2195c325825506d2361a6bfcd7903a2071c0e981b10d2235245438b09013a04d402686d70db61efc3d786f70e26041c08780b70a7635fa6c3c691116d36165488c351519360e38a86fd03621a4409a8107021e02dc29b8d7f830a06240f54d7b83621a4409a810703d202dc6bd4d799af231ec0e98a591afa074452682d1038e290c04e81b10d22021437587bf0dc235fc4fa801f1b06331c51080c3030a06240334d8398f635fc4fa801f03a629646be81d1149a0b440e38a43013a36060d88884994332843754d7f98f6074c52c8d7d03a2293416881c7148602740d880850dd61efc36b81a31442008409d804c9afb1a44347846708d6294c61a8a509af3071c0e8808d0d221a3c1a68d49150e027409a804d0dae1b643df87c10dd61bdc3718d79058a0b2c5758ad91aa635bc14e829f141a00540328d7b831206126bcc1d1038e2a1c09a809d03a62c240d886910d1e35e451780b90212131c5818c35160a119c0424d7983a2071c543809d03a62c240d88691018606140c4808508ce11ac69a8b049aef2bac1a68a4a9aeb02fc0dd834d1ae705c46b18cd30e1132ae006808519561afa6b8c6f3050a1cbe3c0872e995f1a3c5538caf15ad0aae11182aa9adf1a3c15682989a27344c0424d4f813a025c5408d4f140535b605d80b914ce31ec52342ab8d1e0aac14d4cc78262331a6b5cce303d124d64e289349acf025c6b34d69813a025c5428a7f18b627f26b3c065009e359665e86e49ac702fc0834d6185b60e7a52bca570109357e16b829c9aa31a3c4214d4d8de61ba4042846708d634d45484d17813a06d40f4810719a61c4a4f9c6970d22060c62f80c3035e018463d89f31442331e09d8a4298bb1cbc3c086e898b7029c159803a98671dd43aa4843844a0b7c14e48039006037c4214c078e5e003455dc7810d912a5665281ec94af1e7437849c5938a290c0a089c2938b04e409b89c8926b295c54a813513cd1f3631a86228f6b0ebc1cd47858cd21a1a3bac7b70f691d2e5368c7b14990ece3ba87850f990d7e097833481cb03941af874b14f60ecc586473595d61a5c34886930d1e0e941db81c7030e060c65c8015018606245068a2f0136009c03286e30f821cd417c82c105861fb614e8ad8876731ec34b86910d261a5434783b30fda24d41db81c7030e060c65c8015040e0aec14e80910ab61a44347891f124a14e45a243b38d2e195c32586950fda0d2c1b4826707650d2e347834a926b1a3c47b47ed8d1e21723a5c35f01ca1a3c6a5828718b629ac3a58a67058a1fb41cd839f18ba0d1c04781cb0b62188c531825f0c52028461947ed86be039462d8a6b0e960a1c1d28a67058a352c348868f1966327c04781b103b2298c6a28a77014230d4539846718e11d2e1818d4b0d2e1a541d9ccc704e20ada1afc0e50d1e2174185830511ee0d7c53d8c7b0d1e195c325827306d222fc1c98b0c86bf0e7c0e8835e81cb3534072435f8766298c6a5868f1a2e09f41af89c50fd903963a586430ca61a5434780e514da09dc53285ab125208dc44a837306d623dc1a5c393117d039663d82ed0c86195c329864b0d2a1a3c139827706d216ac45f892901ca23dc1b98abb1129039614f8d5318f60e4c1d48a4d15b22b0c3a982cb06961cfc072474b8c86195c329864b0d2a1a3c6a68a7b18f61d2c575893511ee0e4c45f836906d609c444a8aa70b5608dc4944935853e354c56b8c7b14962bac34b86930d1e0db41db88bf038e35441a6827115811d2e14f8d530d1e1a5c34886930e9623dc1b6837b06e60de41db88bf126a22543f681c7063a060c65c8207140224941188c0718af315c199474b98f6195c32586930d2a1a3c17989331abe0e4c45f836904d6099c3a54d5f85e20bbc14f8d5318f6293456c8d5505420a8c5618aa9141a086c13d81a305162764517872b1a9204c43d786db0099357610383b69ab30c04314861c9a9b0a7c3478c791a96316c5348d17193e0d7c6a687ed14c6))) (q (q (ReplayFast.packedGroup 6 0x1bdc0c4818d0f7e35fc50686d7009e316c0118aa8869f06c41a4834b026a02741688d8e86970d240ee80ff020a076c1108135013a06c40468a67158602fc6b18cc71a2e1bec501818903161ebc514874f18ce32f455f82cd072d0d260ee80ff020a076c29a8221026a02740d8808d1a9a299c56180bf069e0d246638a03069606240c58a2918ce0a7c65e8abf059a360464d8c5b0fce2a7c0af8023042e2b2c142872b0e521ebc3e086db0df61c44027810909d607ba6c0cac3157e0b3414f8a2903621a5c349869515820edc15b8343111a0cd43a1875b0f9e31c44aa86a6997b0a7c6b782b115822a7c163802305f2013465e8736869704145338135013a06c41a54cc7820a299c09a809d036206341a54c9b8362023c046868f1ade316c55f8a9f059a085c1a5818b1452319c14f8311050a188c3948ad30f82255464d434b817e331c0b84221874a08841a3839b069635361a687ed1afe041453680bf03ba03fc0ed8135013a06c404786910d1e353402786d70f7e1aec37b800d02120ee425d84530aae2c142b08d809a9b007c0128d4d141936060828a6d013a06c402786d70db61efc3d786bb0e2600340f583bd1b022c023f6c08d0d1e084c10d87ec9aff077407f810503b61a4420a8d7f1602106420e8b03160e134c2b685569aff041453680bf03ba03fc0ed8135013a06c46bf81090dee1efc3708d8108ba34cc5064d81831a11745064d7f811e1a4425d85570ada2c1c2608b031ae70f142054d4d88ba2c02663c6910e121c1c3d787c10df61c4408481eb097615842ab434b874a08841a3839b07262b0a110c135013a03fc08281b104420a0c5338d630dee1bf43df879d0dae1bc41a58085198e2a7c670c0230099331e04e8087009a007400f8a0318b601e456082b11a75324e00f8ce08697023c04686910cae194c325868f12aa24bc5698acd0c4e07641b48ac31b0e0d2c21c8ac9186a173a141c135013a04140d88d4f050629ac6638a650556324c5344cc7826a027408281b1011e023434782151b1e3374169878114fa1c946a642838362353c1418135013a358c37b87bf0dae331c5058d6d803e01326a7c135013a0b146c74cc7826a06c46b186fd0f3a1c8c37b87bf0dae0274047808d0d1e331c6c7804d05a6000c0118cd51a9b097467dc5b10c4d33860c6806499ab2ba41558abc998f04d40d8809d19270b2c6c7422184421a5c0ee810503560a0e09a81b10506358c37b87bf0dae1bf43ce8723026a02740d8808f011a1a3c6c7804d058a0b2c1698003004632bc12e8d6f0b62189c5744283826a027408281b1011a363c16282cb14d635bc5344221820a062409a81b114ce02fc6b941058362023434886570c961a3c63d81d103a6071c67d8d4d020a08841b48d4f15862b345408d891b362afc6a9829d053e00540c2818905060e9c6c38ac11b0635bc3ce8a030dce0192141c1351b12353c0f48d170e2a35b43ce8a290dce068c0328a028443023c046868f044234e414143f788ae2b7a141cd51020a35340e381d103620a0c56c8a83013a04d464980850dde0fdc3d7800119c1324e6a8808f011a1a3c16a82c715d21f3456b43f79a9a071c6a88a83026a027465042839a9a071c0e88c7b03621a441fb8283198e04d45438d67144a0b3400f80c3010a061437581890f7e1b8403282a31b310a0e1fb81051a9a07440d882830002352408382cd19a90a0e1fb81051a9a06c43488283030a02dc64943f7838e011c04e82f5012e0fdc5424283838e011c1418d7f03a20a0c6c08d7b859a0b0c575428383a206c4047808d0d1e0a0c1fb8ca1010a0b3416787cd161d359e4fe81a314490fde0b580e5038e023c046868f013a27f422b8d9715210a0e0c4816b01ca06c404b83f7050622121fbc097044204146a681d10362023c0328d670dca1b8c20a87af0f821bec376810f010a12ec26382cd059e2c0c58785c5082108866a881051a9a071c0e981d103622c2454b8ae3013a0b3411080850dd61bbc3df87af0e1e1bec6bd83a704e62be2110cd5103a62b8c6a681c7152e04d4047808d0d221a3c6d08b2f186a114c5928017078e11b40c28b17168e0624012841908ae188c50c86351ace0a8c57c41059a9a33ec0e381d303a206c4047808d0d221a3c1a38221159a2c2454b8d51013a04d457182cd04e22adc011821718d6013436b87bf0ec21aec6d08b2f186a114c592801907720f1c136800d162e16c4082841907ed3686047808d0d1e11942348b25168e367e2e28626871f175c59742219a9a33ec0e381d103620234348868f0442353c5618a81026a24bc6c48d9b157e354c14e829f002a06140c4838f0f821b8c0328a031ade2b041d382c718e10e3e3768711010a0e3c0f44d9b99f636244978d4d038e2a0409a81d11586353c0d882cd1109362600f80211406068c514492f8d221a3c4974221811e023434782211a7311bc2358c650c4e171459442219a9a071c0e882210ec21efc36b8d890046366c69c8a869b37362401182210ec21efc36b8d511a9a071c6cd8a831a73027469c4d9d85aa2ba26cdc2210eca1ebc37781c70362011c1668085013a0bd46ccc2731509365e2eb87cd1539362611087650f5e1bbc0e381d1036209c46cb8aa914fe0b3404e8084955b0e9c18042219a9a08846c48271011e011c348868f1566) (ReplayFast.packedGroup 6 0x2b04388c30f053103ce01d81d501e6088611082d305aa2b0a110cad305a22c3a079cb4b0e220124348868f01e62b34110846908da2c5e6728b2e84430884571821b0362023c348868f010a1bb437787c10f5e1ca43b2828b0bae2cbc61a8453164a0ee41e385b50f6b35e458b42218362023c04686910d1e0a7400c82130446114c55b8b2f004611a41a580850b6216d43758b250f7e1ed2079c7110076075463f80f30442320c0ea86a50fd9320e23781b1010a1bac3df873303aa0d2c352808d0d1e2b645758299053e180417e47278a462bca079c6930d2e00ec0ea81c918fe0edc2378105036203cc5338a6d14c629ac10d83a70e4d31fe2378711020a06c404786910d1e31fc0728a67190629a46a380850bae30d422986ef1a3a29c41dc83c70f5e29bc3b28d78990704140d8808f011a1a3c14e8d6f0032084c4fc801f010a0d2c37585b10b6a1efc53887b58dae1ed263fc03b0392075463f86a5150d31fe23787110362021407986eb0f7e1b8401d81d50d4a02343478ad9053235bc14f8c93141903ce23787110362021437787af0e421d9437687c10ede1c1c37587bf0dc200ec0e481d5011e1a4434780f3186a114c1dc83c708ae31fc64a8c831422063469a4c95958a280c012818d00cd320e2da8cf898ff2a045468a890b6a35e2079c46f03620d3c3528b050a46175c079434f8d221a3c1a74c678bae247a388c03b03920124082808d0d221a3c04e809f012e298c54b8a9d150a27f46b7845715060d3e54885d70a46247a01dc03b14b90d2e63f825a831f027c31a8a4a81e7110c004818f02e5012601d81d714b900ee32b864b01fe03cc01d834f0e220e341b480490695237e3528ae88c0706c434887250f021bfc088853b0a820d240fd88de86970d3463382d1071a03fc0828c8303b60d2c3014c83839a2a6a36dc6910d1e11a42368d848c070e3408281db15f20ed4457404981e600ec388834d01fe195c325838d06d2027c02486db0c06319a36dc2d10d221a3c45b86db117d0126168834d18ce0d2c0244737811e023434786270c4616c4314873704bd319e0828a7a8e231c44586472785a6027c04286eb0dde1efc3d787330e420c0412d86290bfa16c4393474f858a023c046868f0c4e188c2d8862904b61cde61883008e23023407988b50e220d3c01d8105011e1a3c64f8a630e9e1cdc16282cb05a62a145418a9d18f20c443114737811e023434783af150a027c4588a9d0c4e188c2d8862906021cdc3d7872104b633e46c84a23853a2a0a458c5fb050d0d3e0798105011a0d3c45a88b114da327c53148b5839a076454348b1811a03cc1a78711074a1d3c58647b5881a105402847ab8f861eac31f474f807603cc047808d0d1e327c1cd834700920b1416582d3150a2a0c54e8c79061e188a024c0bf0e9e2a44291846701fe06c404780471b261c943c086f30d921bfc38680851ac604440b982f5009224d425d84c703122a346b48427042a102c1dc800c8e9f06c4047808d0d221a3c61a8453151a0064263829d02222a0c37e82cb192a31d2388cb09193e2a5a1a7c03b01e603fc08286570c960e341b4834f07de180c5a246db8362023c04686910d1e1b6c12f87250f021bcc04284390c162cbc5a38c351a891b6e047808d0d1e16c43048627168d180e1a682d101fe06c402381cd0db624d43018d628db7073405f81b10d2215b42ab84bb0222180e37e879d0e46364a1f7ca77039a298a1a7c34d05a2041453d838d01fe041429a81db0697361c05f853501fe06c432586550a8614e42a086c5117222d40fc84e10a0a1f8c02588b0807703cc07f8105011a1a4432b864b0d1e19545338a81193e07341b48ac3159a00ec1418523159230d456384e7098e0e4c45a42838726361a01dc0f315020734566892f011a327c561810514ce06c404786910d1e0a0c56986230c5200ec55f829d0532006414f84531592148c1a483111582027c16382fe86931a44477403b81e62a040e68acd01fe041453386910c961a3c32a803b11de148c2a08ac9190623b201dc08d01e62a0464f8ac3059a023c347828315a6188c31481cd159a24bc0f9803b076a2b0201dc1b1010e027c17f829f05460a84501803b153d0a0e0798a81039a2b340468c9f04431a9456140f38692088456881d9026a0274141834f01e61c4c38a87af0f3a1b6c37d87210de21ce402681350362000408484bb026a0274047808d00aa10541a58caf15f20b2c67c84c70b621044578434b803e000c00e809d0362023c046868f058a1c44180808504b6062431486030c460fba079c283026a02740d881e9031203cc37b86fd0f7e1e7436b87330de21c8c026801d0006007c012834b0e2306c40478087011a1a3c16282f90602021412d829f0c52180c03c8623143d0d2e505845d15d903ce0d8809d026a07a40c481ef069e0a0c0ec810501e602fc0c6834b02121cdc29d87af14321b6c026802508ba2c5a079ca6514ee159c29d8a75021202dc05c8a23007e0d0c0af80f2869f0a0c09a809d020a06c4046868f19c21b5c36d87bf0f5e1bdc389873703de07a41a58a6b058a0be414f82a1053229a21a5c18903b206c405f818b031a042429d8af9143228e416282f9053e319a141c283068e1ed21a4c221026a027408281b106920d2c6a7834f14da2bac05f8d631a2e)) (q (ReplayFast.packedGroup 6 0x1c9e59a83f78d4a2cba10bc03b1aa2012404b834f039a0fdc0e48727017e063c03e83c10a462d1c2eb821704de2ada181cb09141a148c18147279a12115c4fa43f795c6281c29183f6831f19541a781cd0c9607241f684e70092027c047808d0d221a3c311818f0e4e18d457c84c712251c9e024809f011e1a3c0468623069e073404b863514162be422b8726869f012404e809713fa115c548834f077a1174544434f8092027404b89fd08ae2a4401d8d511506320c54e85d7013e2a1403e834f152e075c52180bf042e09bc53f42178046085c603828a9907012404e808f011a1a3c64186229a9b297c05f81769a732a34388818d0761345e5268a530512110a220cc35160a175c220438f8d4a0e3a634ca9d18d20a7c0bb80070509342652c852314a533c65a3852318c533be52f846914a50b3e67782cd059e2c0c3da8b0e99df354456c8add0f6a2ca2361c7af0d85339669b846915d1318e348868f18c5337e2eb8b04998f021437587bf0dae0142662c1310211330609a8108809300ec1398048997b00ec6a88105193703946a38a7c98cb285450f85230887175c2214b29859a367245ac02508320142428c0bf021120960c688248f6b1a3c6cf4289859a0024005817708760a2a024cafd007606c4047808d0d221a3c14486270c4616c42e286290f6a0b1c02481c9039a214404286ef0f5e1d9445a8b4514ba33bc2638b3307f60ee422948b5820a00ec6a882c70362021437687c10e0e29c45928add14a202fc0bb8c6f0a460a8c1d88b1c90a32ca42358b448093012454d47b580922a6c0e58b0c85130124082803b1aa206c43828a6310a20a2401d8d510e0a298c02481b10d2e1a4c3478c651936021445a86ef15060edc3d788f70eca175c3da4c9b88d2326a45ac1cd009200ec3828d5114c60a2463281b1010a1bac3df87330d4a2b8c13888b5156d319601d8d5103622a7457481cd168e319404286eb0f7e1ccc6ca88b585420be2144c03b1aa21c145318049020a06c404786910d1e0a2453e8a9d0392073452f8b47017e319404286ed0dde1f043d787070eca05dc2918b35186a114c59583b9078e131c1f9841916350a26082803b00921c146a88a63116a06c41448cbd0bae326c04286ef0f5e1d943dacc9b011e1a4434786a50c121ed40e68a91186a114c54683b9078e0fd420c8a888f6b023c348868f165e30d42298b2507720f1c3da4c9b8d221a3c36d846f19350a260728289197b2a0c0e68c6d8d4a2b8a144c1b10d221a3c3528c6d05121ca43e086ed010a1b6c64dc46d039a2c5a499cc35165d0a2634986950d1e0a241798637126531b6348868f1553148448f48b59aa206c4428c8b5150e29b45878ad91612072463f8a4d010a02fc37687c10ede33c40d88c7f010a1bbc3d787650d221a3c5828cc5186a0d1c5818819898e1b12024c03b011e023434780490c461c1440c83a716192066024803b011e1a3c04686230e0a1a4c34b81dd076e20644288d5114c606c4348869518da2aa43f688ef11ee0aec638843908ae2cd2554c1b1155131b60d88b0f15531814638485185e61a3c47b808f0d1e0234311803b1aa217fc57482a11b292066349869703ba00ec047868f011a01243118705076e206447c8d51074e355456c481980763544047868f011a0124311870514c61a4c34b81dd076e041434a88f9074e21445368061031a06ac15d881890a30e9c587885108d211b46ad4851836231ba024c6930d2a012431b47119a122cac2328b3485ff1bac042404985fe0754151803b011e023434786270b8a18a40d88b2900922874232845716650c0e22b8b0485ff1a5401d808f011a1a3c31385c50e2218a46a881b10d2e0c0c15d845705fe2b8c56e8adf03b211945318c6e85ff1a5401d86971aa20c0c15d84570e2218a4161885103b20bfa428c03b011e023434786270b8a06c45928b2f08ca31ba17fc2c30d261a5401d86971aa20c0c15d84570d1e18a40ee81b10d220edc58683a705fe23bc47b843916650c0e0ee86970d260c0c1db8b0d0fdb0e9c42847118076023c046868f1a7218a401d8d5103621c4453182710fd9298e6bd82c715b11fb60428c6f0dd61efc3998aad15b20a845544711807606c466083a503aa0b0c3f6808483ab00ec079cd5115cd01266a88ae70586021437587bf0e662ab41808b0d074a330201dcad1011a1a3c079803b039201240ea8711152e02746368af9074e1d3c109821b14c531b6047868f011a1f32531c29d15c51c46388808f011a1a3c07986270b6200ec0e48105036231b4531809d1926326c657c29d04260d2a64dca69192b086c1a54c938d221a3c233846b19bd31b6388808f011a1a3c07986270b62188c01d81c903621a446368a2319060d2c233846b1b09320e04f86351509288e046868f0426086c5114c6d83aa1c44047808d0d1e03cc31385b10c4606c434886530c9602742e783ed186a31b4109800704360a7469b84670a46021437687c10e0e05da636c6290696096c233871d0f7e18d43998aad15e51fb6636830083ab1c44047808d0d1e03cc31385b1007607240ea804903622a1c3f68b09013a0d2c63fc6910d1e119c2358b05186a2c0a388c08f0d1e023407986230076075463f82d1058a0b2c56c871115d531fe047868f011a03cc311803b03aa2b0c16682c7157e) (ReplayFast.packedGroup 6 0x12ec3478453078e0ee461a800b059a06f404286eb0dde1efc3d786e10eca1bec6cb8b13004a05bc5658d3515e20ec415180689a6b0b646c0416f995e1a44347851f08f6114c1e38c350076156c1dc855f0976002c16681bd010a1bac3df86ef0f5e1d946cb8b13004a1bb43e086bf0dc2086c006816f1a69365e1f9841b083215b458a47b585ce1ed265ec2e7197936461c686970d221a4c3478af118262a341db8d7f874e23da65ec68f092a188a596c6530c961a3c16e86271afe173a02ac6910076118c2ad8561037a0fb4232871119b2304c2b68cbd15222cb416e814115e60e9c02a8ce303dd353e348803b19ca157c25d8b2b1a06134c05f810902722d02681cb2b19d2297a67dc1bd1b2d339623f84831655336620d856d165932be2908b32992b00140284ac59a4e325216ac2dd1a85063e20d8b40801706f428f86910d1e002c21b8c3508f6114c00c83c705aa20b40c7829d05360b5c14f8ac518c62bc45898025076233646574ac58d1e1a4461a846d1636322445a80251aca01a2416c6910d1e11ec22983c70076156c21b838d02d61a5c3498d3715b611b420c8ae908ae356c609848f140e06ac16e8a83076e063456b83a710590b56348803b08f6157c25d868f08a60f1c1dc8019186a0e3416a8d51031e0a7411082d7010a1bac37787bf0f5e1b5c3b288b5158a36445634ac587e60fec20c85b515890b56348803b08f61a3c22983b9086e34dc16a87650f5e1bbc04282c11ab62ca2005c1bd0a3e00ec348804919f6002c236871108d233946748d5119de304c4aa834d1522353c57982d71afd002e079800a85ab00ec348855f0ab612ec1f9841b1b3d002e67d82d5037a021437787af0df6147c01d86911b32002c5658521163a33a423f8d0314a52b2e01d8691158e33a423f8a470abe02fc25d84d3021204e45654d918dde1ebc39086eb0f7e1ccc36b82d500761a3c5788caf053e0a6c00a8213044609645588347069a3384528812d024532be16a869105f20e9c6098a8c80170b540de80850dde1ebc39087650dd61efc36b803b07da32bc5648d2704b6097c0058003068e0d341fd804d14a612ec6c84caf810a1bbc3d7876500761a441e08caf1b4a02442af855b09760fcc20d8da78ada2b2a6d2c6ed0f821afc37587bf0e2e1b5c3478299053a0a7c00880150426088c54f8023001a013411c80bb025a0cbc07c8a28995f0f0404286ef0f5e1d9401d86910d1e16d41fd84bb0abe02446574d7f88fe35fa6ccc2d5037a021437787af0eca00ec3488adf157e366456e8ce908fe340c5244d9980761a441e085b507f612ec23a855e99f7147c024838d0076195c325868f15d22cd46a88ad319f61c4421c8ce906d2297c1a688be99f72ba46a88ad3071a08840de803b0d22021437586ef0f7e1ebc36b876519f62cac674847f14be340e2af80bf069a12ec3624cfb80761a441e08cfb08362d0423a856d0ab533ee01d86910d1e0fcc02884bb003e008c2af8a1f157a02446814cd58dde1ebc39086eb0f7e1b5c5748d5115a60e34110803b0d1e335416b821519c20a7412c812d002a0d1c1a6812314bd012607986910076120c2af81bd1b3233f467d804919d2134c4cc8abf15c229246d1c1391b3b0d346c740499b36012456e4d9b87da11946cd4cfd858e0b445604cfb8076366424181bd0d1e021437787af0eca1c846ce8da115ba33f41718cfa9b431a44241855f097606f46748999157e365c524499985c6266267ec68f158e2b741718cfc9b3b1a4401d84830abe12ec2ad868f1b3a0f041fd83f30b62106c31382e31b3f15b45704d9d87da366e0248ade9b33120c3e6c68f05ba1f326cbc0bf069a1b1228fc51f168936562da834a9b2304b40944d87959a2d1c329864b0d1e2c942e9892d8b6a24b26b7c2d71add36161518d689b070ebc1cf4d8188e235fe05a80929af3180468748b5965622d458d4d69803e01a26adc47d0d1e355610b862298630c046188c7499bf027c04b8a0a997b00ec23b868f0c4618d44cc809319072bcc56f838d0d2e1a4c34a80b301522a441db8c07942a0aec544c2a30fd9266634b86950d1e0a6414e8093044607521b3c3f3009e12ec0968124869f11dc329864b0d1e0ba41d1862706ce173a10bc4990125075605482be831f1a3c171829d00321a4423e8452820b16c41a5404988ee194c325868f1aa20b8c6a1403b8d1e023404781050092027c04b803b14d627e422b87cd197900ee0248097013e00ec047808d0d221a3c1a781cd031e0ec410b872703aa26645978c67168d26660ea82170092025c0c783b1069e072c348868f123e26643528cde9333085c348808d011e00ec024809f031e1c9c1a781c914be266448984bf0a762d042bb891a933306c401d8217069e0724046808f0092027c0c787271a9a1c243d786fb14be02fc59581cd0d22192c32a84bb09c20424213804b11fd1c9e34786230f6a18d45784217831e012404b83b116660d3c29181cd1689063e1a781cd03960724024809700763544348864b0d1e19541f684e7031e085c46f8999123e244c58785d715121c9a587cb47098e297a4ccc6550c960fb427386910d1e2c245268b0f141a131c22b8cdf1331237e56c830391be2b8a10bc18f069e07340e58049012e027c1818a890e4e148c10b8af89513322435284571431)))) (q (q (ReplayFast.packedGroup 6 0x2bf2657c34d116d32a6348868f199531a625d84d919f6297a002c0850dda1f043b7800b000a10f2633c6a51599316e04286ef0f5e1c840058c7104b20d1c1414b2d831205d2590c03b13312c4e2ff89a895632bac508caff0d4a2be24e2caf9098e292a4d5c6910d1e26b430489aa92671a9440a48ff88ee11cc59548e388e62b7240ac6910d1e2c945718b47186a319c59744438782110a220cb0308822d2a382c3c1087914fe0de81bf161105be139803b102a05ba0c9c53f0109063e1658c7482df2c34005803b0d22195c325868f037a05bc231818f0abe156c59685610326147c61a8ce909a60da467782830e0a25541a6860b11c51c1602386911a9e2d0460986f7138a2a743df8d448a3f1a44231803b0ab6002c0b586970e22115c22a8c130ada123c0d58b131a722c8420e883683271a44231803b0ab6002c1f6871108aa15b42478aed11fd063e348868f031e362c5a3846d08d224cc28f418f88c61f320b7c1bd0076064c23a8b2d0442021437787af0eca1bec0b78d9f1596064c23a81bd0076002c5968221010a1bbc3d787650df605bc6cf86eb0f7e1c3c36b86910ab615842af84bb008e195c3258cfb182615b40c78ce906d2290c49a828303dd063e5468b21028207ac6708189031a2ac462d8a1082df1a4401d855f0976156c6a7856d031e05ba0c9ccaf0f9a1c140de8caf0f9a0884042800b0d221a3c0c983ed186a31a4654838f123d32a601d86a515c602d46544c69837a021437687c10ede1ca4383800b19aa0a2463141938442002c34886530c96174c28f8cbd0dda1f043948707037a002c66a80b5043605d40bb828518d202ec14f8a3f0326069450f4caf88ee088465784730a3d32be329864b07da174c568800b0d2232bc65ec5b5123932be0de80850dda1f043b787290e0e002c66a847116660a26144843c99530b5c04948b1810a1bac3df86d700a2000c1a54705959a1a94569451f964a1a9459543f9957e35bc50142cf8d4a2cd20b7c3ed07e60fe41dc83c11b4e349c59a416d941a35bc56c400b8076147c005816d013a027c64a8815191105b601d88b102da0b94654416d859e22c46a8816d02de002c348868f16062bac61a87b514c6355c38242cf9162330c176816f02da22c416c8727007634d40058d57059d22c665e8caf1a7622c26a2c70f03dd34ee6578d3380762052657ccbd0bf605b400586910d1e2c0c6578c351aad32f65a58cbd169632ce174803b196532f628f800b02de1a4401d855f0f9a05b425d868f15862c0c5758c95186a33a44cc8d3b03662c145268ad90e0a10e405f821b19821bf43ce872d05150b3e1678704995f0884382481585b6360a382c16d0a3e1a4401d816f0abe12ec0058b0319d2134c5268b07017e06ec09c834f810a333c084416d8a3e1a4401d816f0abe12ec2ad800b02da20541a78b4b0e0a11b45758caf192a0b2420d81b30282021437586ef0f7e1ebc36b8765009e00141f9434f87da1a4428f803b0ab6157c005864b0caa15b4271834f161920560b6816f0016147c40a8b4b08da367c65e87650f5e1bbc04281b3050e32563488760902b1a4428f803b02de156c005868f102a106c65782e91aa920560b783ed02da34cc64a84650a3e1a4401d855b001605ac34b86951a860ba41718aeb160a2b6422b8c13141a0aec0d58a87091e063415188149a870fb46a24d338ca6192c34782c11a8532561f6851f0d2200ec0b7855b0016194c325868f192a106c65782e91a8532be2b68b06992b0fb428f8691007605bc2af84bb195e021437586ef0f7e1ebc36b8765192a0fca657c00b0a3e1a440d98d4505d21d866098a8682db09cc1f6816f0016147c01d82d5169611b46d28d9f0eca1ebc3778085036605b43b08a91150e0b6c6c047618d22304a0b6c3ed02de0b545a5846d0076369428f8d9f0eca1ebc377808502da06cc3b087bf0dc210dc6578d331629367e23683ed0d2200ec2af84bb0ab6367c1dc83c11b4e349c66c83f89b4f1a4434784529b4b0b046c182209b3f11b4348803b0abe12ec2ad83f307f6106c2da8da6997b0b241698ac08017147c01d86910cae192c347838d0016025404e809f012e322458a8cbd08ea35e41d88c1315222a345408ce9165a0da45218a9d1b2f0d346c8c5d7117d32f628f800b013a025c65e809f19122c5404a803b02de35e422b8cae9af30b640494cbd8d22304c4fe4caf87da1a44329864b0d1e0b542e98c1315222a7454085d7125932263488c1315092c563488c13150635bc4fe490195d235bc50f42d58ca6192c34782d482df11d428f400b8a3e00ec348868f001632bc21b8c3508f6156c0b78901162a34d465e8d910c16318a58ac6910d1e147c23d8c350076156c140816b0d2e1a5458a8b2d15e20ec403082a318260aec54681ab031a204a58ac68f0d2230d421b816b0d2e194c3258c630ba60ec40308c13092a34e40d58d79105524060b7851f007632bc005846d19122094429c2e71ab52096348868f08f6114c1e3803b0ab60a041c686970d261a545968457182615b424a848f05760edc4128aed1202214c17988e895db106c20c8b14904b1a5c0b581ab15da282c542841910493226348868f0a3e11ec22983c70076156c0b586971636115c64484191826123c54e81ab104905be348851f007632bc23d855b0abe) (q (ReplayFast.packedGroup 6 0xec002809500160274004809f00fe024c1848307124223bc317816d8f4e1d6c3ac83ac80fb1a4400580090d1e247c329864b00f901fe348868f123e194c325847300fb174c48e860916950156002809f15fa001404b816d000a025c04e8b1500122404024c6a516890026002809f012a002c01d869108ee1f34575809305ce2b040248af100120d2445b8d7706f204a43f5812309b2030457b813f1459012623b87cd000a027c01d809519be1a440058aeb01260b9c560845715e601fc03d83c100120d2445b8d7706f204a43f581230976012c05b83f302ee32d43b14009807611dc3e68005013e0024005809501260b9c560809d150a01ec03e86570c960d1c1b48c7506da05443938724800b05bc002828719660016002816f00161a5c34886930d1e01246c581b300aa247c3058b4718260edc54e8083874e23ba02ac0050092362c348868f1aae2d2c5848c3508da147a024c00500920b9c34784630c4600ec10b404980920014040808308c600ec023869100aa05d463f8ac316122c0c2af8c951826136c26984bb149a24d405f8cc10dee1bf43df879d0dae1c8c0268cf9004a16c421e417580aa11040b7800b00761a5c34886570c961a4c0ba8c13076e0d244778369074e33a4546417584121a44005804900aa1104002803b159a2c940ba88b706920d3452c837902521fac09184d901822ce409f8a3882eb002c3488acd0102020c01d834718ea0db41b7872511de1e041d3870d152e05d4059818904150826005816f0092110402a820905021a5c34886950762115c15182bb10ad0826024800b0d22001429e891b0a8e244c233892f0a6a0a040b7803b0d2e1a4c6418b1d0f3622dc1a4834d076e081c10483731afa20a43f588910246037c0608a348f37002c04080830076195c3258693068e0da463a811b09b20db4392857b0e4f1e04105870d165901562208049000a118c005816b00761a5c348846508d601545848b050ab63254609845708aa15b424781ab141a2bb40c6883680ab0014235846502de002c393882500a91c9e14086970d221a54597845705762864221c2a310ad1106002846302de00ec22082e70e4e356c2328af2888305bc5758049000a002c01d86970d22195c325869308822bc4654846715f2304c67483b706d20d261418348888300140b7846508d62bcc4128af8809300140b7800b0d2e1a44349868f0092362c0d98b4b08da11a41808c130a3e0edc36d8c35160a0ef61d3834886031a443478b168367339c57f4049800a05bc01d80f315b206cc69b843708ce012457141b388d6366c4168ae281e7118c4cc400993322b5a002c16f000a0a1c6598005998605bc005803b0d221a3c0d980051aa2298c04286ed0f821c1c394876f060203cc004844114c606cc348868f123e05dc0ba8007017602fc0c48285053e0a8c15083b10f36345c35285d7102a33a458e400981e60c040d98cc302de00146a88a63010a1bb43e0876f0dd61efc370800b00122d2c2218b0508ae3614506400981e60c040d98cc302de00146a88a63010a1bbc3d787650dda1f043b787290e0e002c01d86910d1e247c0bb81750012001c05d8189050a0a7c15182a1077a1e6c3528609168a0fec25d855e8f3728fc50f8abd007e26aa1dec08b08ea11c45a28c650d4a01e451f803f157903ce0798004860306cc661816f000a354453180850dda1f04394870701e60b9c005803b02ee001c14282a308ee024c0548a1c800b06cc6618b210442021437586ed0dde1efc3e087af0dae1c1c394872106020ef4002443d982a2c021dec00b044206cc348868f123e05dc003828505460ec41de895715a50ef60d9800b02ee000405b803b18ea33e40268347163604b40918d4c800b0c040d98b210442021437687c10ede002c348868f000a2c0c5618c35160a1e6c60a8b01077a10f23cdc0850dda1f043b785b10f360d2a002c30103662c8411080850dde1ebc37d800515a62b2c6334005860206cc59082211986002c49988b5162602442d8800516371a443478609123d001604286eb0f7e1b5c6318b2b000a30540288b1b082a10742088c69168124ce1808b2100162ba469b84371b3224ca589c0850dd61efc399868f03260d2c1a3821305060a6c14f82f8916b330c3478c5a860306cc5908221010a1bb43e087290e0e1bac3df86d719860fb4180864b0ca6174c00586910d1e247c0bb8175123a001c05d81890c120a1451f88b5053e0a8c0208a1f135702a403c43018c962c8432983ed0ba608840d98cc300161a44347830115862b645a585b513520d2c10985ff0e0b0a6c14f8c6e86032b440058b210c96194c1f685d30366088404286ef0f5e1c8437587bf0e66330c3478cbd0e0a18a46378301053e0a0c14d834704260962382c64b0ca60fb42e9800b0d221a3c38285b5162626aa382c00b07da021437687c10ede1bac3df86d7116a11543828b34997b1a4465e8ae898b70a7462d8298964306cc0b78ccb1641333604286ef0f5e1c8437587bf0e661a3c63a810507263562590c47702de2c8457341b3837a06cc64a853e999735ec661800b010a1bb43e087070e52332c0bb8175000e0624142829f05460a845018ccd153d332e37787af0e421bac3df873308ee1a3c63a8cf9068e16c430e862906020a0c5864c5b84260a7c62d4cc382de) (ReplayFast.packedGroup 6 0x14072864b0caa1b1404286ef0f5e1bec23a855f0ab612ec271856f13e60422220c8370d2200ec0c380c3016e31ec1f68711000a039430880850dde1ebc37d86c50882175c5878cc5147d1106515844115c51b163d38a5e8c23294c51a8b2f0262131c1a7441395e62b5c2eb8afe87630fb400283b118f6104c00484751059104e00580a904420ec4348803b030e030c05b80150c9631ec41483ed0caa104c308855f11c6156a308c0a90442002c1d88c7b10521a4401d8187002a02dc061841307da1c4404286ef0f5e1bec30880a9001608841d88c7b0d2200ec0c380b710520fb438887630d8a354c14f83ed0c96194c2e988b518de16d468746c59aee292c4e286c48ec70ec463d88290d2200ec0c38015016e030c20983ed0e2220941818ac50ec5104e3478091053a1faa054c00500761a4423b892108260b9c3da8a711946061c04980c30151104e490847700160014348893318f6104c48dc1c1036e00246098a428827002c23b8921126631ec01d88290d22061c06180b719fa104c2af84bb126a291c5148ac90262042437e879d0de2246c042493588ee1a4401d84130ab6002c490893318f620a40c380c3002e33f434789350c3a244c24d840c926b11dc348803b0826157c25d800b124224cc63d8ca31052061c061895705c602dc67e85b1126a33e410d8725020a1e0437f891b14a624be1a681109237195c32583690016001407286970d221a4c21c834918260eda209c00b08ee24844998c7b007620a43488187018633f42098d89148e28a45668131125e2212209c00b08ee24844998c7b0076328c4148691030e030c4ab82e3002e33f449a89130826266448d44138c9619542068413084e13824ccc21b0b62041467c84670e4a296451c8781069a04c466e4957807602a4049491394a2244c51940a98d2e02a249aca2b12262922499ccfd000a00ec3488a6b14e2299c04f89330abe136c2698a4114ea07046d14933800a00ec4cc8a69043629ac04f800914ee324c666492188ee00ec34b86910762328c0c380c312420b9c04980a9816602a40d7492188ee0fb41d88c7b105a002c41486910076061c0618cfd1a860b8c412891d9592246e5298a3512270d340988d8e905b001401d86910c9619540e081b70012290c2af855b0ade138a414c03b013a027c6758cde904b0f042328cfd0d2200ec0c380c3016e31ec04286eb0dda1bbc3df87c10f5e1b5c35f86fb0e4220944148611948e28a43088cc490531a4401d8187018602dc63d821b001a0084510834d18e92096348803b030e030c63d8a2b041229220b7cd7b14c62b5a005c00501ca00ec348868f00fa05bc5368b4b030e005c00585d70ecf2c141c7c47108a5002e0b7800b05ae2b620b7c07d007620a41c78d5105b205bc416438f9052001401d86910d1e0e3c3b38c3508a629c400b81868ecf01f41108829000a039401d86910ece31ec0c3816f016e030c16b8901104a31ec56f8a49038223fa480ca5f15d22b4c0e0834d190e205247fc6910076061c06180b718f6001407284690bae2afc5158a4902620d3408386fd0f3a1bc4042809d012e2a0c65c8a068ec7001400486910076061c06180b718f62d1c40a8d8b0dfa1e74378876301091d9e01d868f106e0b5c14c853d861a024a1c7c07d044220a4002803b0d221a3c1c7855f097614f421b84530032005c1dc8c5f14fa299c68e846d07f61d9c3c087251abe001467c8a688a7b20a4348803b071e157c25d855b07da01f4110864b0caa14f463d88e38ada138a29ec3ed0e22001453e8a6714e620dc2da83c105560fec5328767042a1e04392825a871f01f4414800500761a44347838f08a6005c62f853c871f01f41f6822110520014072803b0e2218bc0b782d706060e3c45ac6910076061c05b8c7b000a002452f8b0f15a60d343628763813a025c3b1416f8d2e1a440b74837800a326a414c273105120b600280e5007629f46c08d469053001423a809101ca00ec348868f105223fc4168187002a0a7447185d71b0211cc58e482d88e629c2414c09100763604002800900fa088404880e500761a44347882918f6061c00a80b701860a743f5809d012e0c0c3b185d7152232e450a482988c6024400280e50d1e29f45338d471ade0a744fc8213012e3652412c5d716651fae231800501ca1fac04286ef0f5e1bec40a85d71592294c3cd8a34902b297c51f879b15a51fae2318047157e29241a68085199e34c23e6c1c114be294c3d3c5d714911e6e1a68d2e8ec72a7465c8a1e8e4f2ba42da8abe8c5f001429eca7d0a3f1a9453b4441898e331221ec2d1157d0ec60028a7a82df328c0c380c302de024a104c02102eb04c4026416f814e02c40d7407f87e632b436b407d88ee1f32005c00500761a443478a6d15b233b40c340098382071452c8c7b14ed0016002809d013e00240058a85050e01561748c9e801734cc004c005013e0274004800b19122ac2005cb0d0076002c002807d05b2360402a80950d221a3c48f8d7908ea0e3c0048b4a80fb015401d800b000a025c00480950d22194c325868f00fa28345a58457160a175c03f847301260c244d68601134901fe5618b4b0d22194c325868f0ba62c0c2da89a880fb0154140800b000a002404e86910d1e247c03e83ed186a01fc35285d7102a304c548407f8d22))) (q (q (ReplayFast.packedGroup 6 0x2404686530d1e076c056829d003201a4104c5cb181d02b6181825f0d221a3c45f88b70bae33c2054c00903ae0a22031c34d017e0b44348821b116e09842a080ad0e4900ee03d864b0012023c16a86530ba6195c01d8ac9166a349c1b3808f05aa2cd40eb83f68077002404782d50442192c32985d30e2206c404686570d1e02a41b48063039a2d2c1048281055635bc14c829d053e084c14382fd158e291c54083f9153e0f0405f818d00520264006803b00c90bf61a68a51148627d42da809906950a1e5688d211179082632586530ba60a1c17e8ad080c7195c32580a906d2002404782d5011a1a3c10488df00c60a62054c009011e0b540eb80a886cf0da41b38a52850f1a3c6c88286859b001416689d080130024586443d816a11cc0494063887a0ec4031443d8c96194c2e98ad10caa192c27386910a42238446c8d21161e2caa004c00905ae0a2405a830188ea024a144c07d015309f4034c00513e21a944f5406386160d2201dc6c30dc9002e68980688013194c325868f0016002464d81bd037614fc5828ac315b22d2c5268ce90bae174c4968b028013018c53681c1001200ec5204063837a06ec29f8a4d007733a401d400b800a02a403e8c9b05120c0400586570c960da404086910d1e018c5648a53166a086c05f834d117e1a943048b2f04c211fc2af8725097602b63c086ff0221018e1f686570c960da404086910d1e0b3405680630a42247c36285d7069a2b4a12fc25f0763148c684834d1599018e348868f116e22fc21c85230d8a175c21d80bf15a62d1c672821b0abe12ec67d81110dfa1bec3ce87af0d8e1cb4384800d050a05c400e8063053e062403c8a1e86030014005864b00fa194c2e9865701520da41808ac914a62cd46938367869a22f2180c28900fa195c32580a906d209f416642fd8d1e0d345288a5f0d8a24b2166c0050d1e273c4e18d9713e10a2603e8c9b0cae192c05483690102001434889d115b22b7c55f8a4915d202fc1a6828718da11fc2af84bb02221bf43ce872304f22a8c10a8258850f1a44329864b15ba174c393852111c1097e1da83488327195c3258369000a1a444e789c313b2305c65740a9815201f40c942098412175c3528d86841308245a3419384fa064a104c6a51695064e00286910ca6192c34789cf13ca27c42eb891f182e33a42e9892d13c105d6002827d13c905be3b787290e0e148c002828913b102a6002827d13a1020604082cd05962b0a040c43d15b101fe1428007043605dc5648523159901ee002800b84fa2762002c00b000a0a1c65980048077120c16a400b9a660016002803b0d221a3c03d8a6d030e005c3b3800500f61d2c53686910076061c0618a2f0262002c4148d4901ca01fc5618d5115b205bc2eb8b4b010222140e181b50ec22c22040c46308ca1ed4581407f800a01ec3a58a6d0d2200ec0c380c3145e04c46518189001620a46a48d010db21f04371807f036a2a1c65c8067141901fe005807b15d600143a58a6d0d2200ec0c380c3145e04c44148d010dae1efc37b86eb058a02dc042810908c6119c25d855f161101ee005800500761a4434780a9186a01fc6a8816f10a601ec3478691186a10dc002803b0102318c5388187002e114c23d86a506010206347869100760204104800500761a445358a4114fa027c23680850dde1ebc3b281931b4e0ee41e38a6f08320fcc25d84c70abe29da040c005007631ec5358a7d013e11b404286eb0dde1efc3d786d70eca064c6d3801707720f1c537802508320d9a03fc68f0d2202a461a8005007605d403dc07b0102002423d855f1b4e20b425d83b9078e31ec26a8a6f14e22bb4012807f00a105d60058cfd0d1e1a440548c35086e001401d8175195229c4563809f18f6061c061891282eb002c054868f0d2200ec0ba8209830e005c1c7417599fa05d421b800514fa29ac5338d1d08da027c0c98da7078e29bc20c88b0832711ec3174175800a00ec23e8da7002e317c53d40a9800a039405481751aa220dc63d87cd015205d46a888370d2200ec0c380c3001620a463d800501ca2ca41d8819318c6294c51a8021026232843058084832702a40ba8d51106e1a4401d81870186002c4148c7b000a03942098b29008e1a5c34986c503260214231871108ce11a421c8a3f168e04c42af8c1309a60edc54e8169074e1fd20c9c00501ca354436286eb0f7e1b5c0c985d7041228aa0c9c6eb0f7e1b5c1048a3e82eb0ec4054800b000a1a44110819318f6246c00580a9076208840c986910076061c061882918f62474054822100160ec40c9844102ea11a45a541759aa61a4401d8187018602dc4148c7b010a1bac37787bf0f5e1b5c37d88150a3e097c6c48a4702ea28a212fc0850dde1ebc39086eb0f7e1ccc370829f000a039417e85fd0696097c0018215069a01a452282b113e9147e5258a2d0f362b02220c6910076061c06180b718f623fc4804193800a00ec53e883714d629cc5388a6708d2064c0e0800919d229020c9c09f000a039434780850dde1ebc390844114820d340c982590bfa084c3824441800a00ec674851e876302a4005800501ca0ec46a8883718f620a43e688370d2200ec0c380c318f62ca41f68711088215bc5298a35004204c404286eb0f7e1b5c0278cd9182115be348803b030e02dc63d8b2907da) (ReplayFast.packedGroup 6 0x23c31386230b6218a403d81d700fa01fc2e784291816017c25d812d15a206f412d87250e3a1e043df86ff0e660bec1d38851148501fe00289cf13920bd41d3874e80fb16c41098019002233f40de80050ca6192c4ea8ac1149635dc05f82610b9e1c942148c0b0f02017c25d86ff025a042a03dc0870d261a5c1db8019002233f40de86530c96076c03d807d0b9e10a4605811900bd01f600289eb08ce01f203dc019000a194c32589d515f2148c2e783490242302a034c6950d2e1a3c1718299053a088c15f829f01e633f40de807b00d201f600289c905ea0e9c638407b800a2754034c0a31a81018e0de80090cae192c3478069011a023c31385b100f62b2456f807d039207341b48a5300c62cba03ecadf04362bcc54883a701421d3a03dc68f00d2023c04686230c4e021c32b86530c96195403f81c9039a0da403d81930062173c0b1842918a2138402f81f703f20d2429183b11672231c461407b801201ec03e817280f71a5c34a82bb0cae192c1b480050d22274456b8abf15c62924291834d00f6213203fc68f00d2023c04686230c52189c2d88087001233f40de86970cae194c3258693076e020c0eb8369069202a403f816f0062173c214805f025a05d40bb8a811a1a0e9c55688f70e7610e463e4177837a086c67c87250e421e043d786f30e560a2c1428439053e021468880a1031235d4521417599fa06f45608a4b1aee33e464b8d6282df00144e789d51392270c1d380ad869a22ba03fc1d700fd02a6349869700120edc32b864b00d2023c347808d0c4e020c0eb8369069216c467e81bd0d2a0aec0d5807f015202b45408a89140502b667c821b0e4a1c843c087af0de61cac145828508720a8c65f80848153195c325836915822a146bb80ad141501fe67e8ad7157e2a0c52483a701420d3439b4069801233f40de869100d22b2456f821b02ea07b4609800513ca00c45648cfd037a01fc3e0874d0152058423b80ab00be05bc10840a9800a27940b180ab037a192c32a83a5072e05841a3834d00be05dc529407f800a279405587070e5201fc14f8d11034a06240548a3483db2b7c57986970d221a5415d8a150546026c42b82850e521f0437680850a86304c597417595be2b2400289e515e617ec67e81bd0d2e1a4434983b715220e9c0508105014600c409285350906156c2b0816f00be04b40f787130e2a1ebc3ce87210e7233e4556866f0f3d05be329864b0d1e10a424d8174824b1a44477800513ca1a4c59785410a7223b4478803b0af5041656f8af30d2e1a54603406980121a44329864b0d1e11dc0348c13016604140b9807d02de00c40b0812482ef322c094416f8d22304c0048cfd037a00144e78193182e27ac10d846702de05443e0871f0e9a05dc68f834882ef06f400286430ca61a541d28397068e048c00a800f016e05dc385879d0e5a0a1414f82a1139a11741b985a904a501f60048cfd037a1a5c34886950d1e0aec0f6807d0546026c42b885d0a4610e45668085043635c20f6c0050d22305c22189ba82e71a446098af90a462412082c0b30d22304c23b8cfd037a0014329864b0d1e274456b8ae308ce148c0b081050062049602f84290b9e124430e4105800a27440b0869118262b8c0598a070136021437586ed0de21efc3e0879d0dc21c1c3bf8105041a15842bb854b15c212ec25f84bd14922b7409280171815041604d818902e609ec0008a0100c901a623b800919fa06f400286970d221a4c34783b700d2273c5608a81015e0e9c05088f711de10e42918085159a1bac2ad87bf0ac2123c38781ed03de062c0c6812d1452280c01c805e80d31a4c34b8009076e11dc67e81bd0d22020c2ad855f0ac212ec14482ab04360b5417e8069153611dc34783a7014223dc21c8495020a187217ec56d000a1a4434789c913ce0bd41d388f711de10e467d845d091e270c4ee88e919d2105c4f042d580122bf2166c48f00bd0aae34884770ab615b42af86930d2e0edc67e80050d1e274456b8a8315c20e9c050806911ee10e46d0845d091e2b7456d841711d101a601886570ca6192c32a834906d2047c08d8ce9181a0f5413d8068851312ec0de86970d2a1a3c15d81ab050e086c1448209055627f4151809b10ba0a1421c8d2485570aac104869703561a5434783a701421fb447b88230546280421c8cc9006a33ec23089f502923032155c00513922a244dd4289800a27545428a0b031a204c152827b154d0a1e0de86910d1e2b5c5038a83031a026c1d3825f83da20cc41887150872295a110c6f10109020e349869700120edc67e81bd0d1e020c5738afd0442148c54b83a7014223dc21c80850dda1f04383872900fe0a8413d8ab684431a4c34b83b70d2223bc1d38a9a84131a444778857074e0a8c4fe4083800a1a444ea89c9182e020a0bac5cf0c3902a605d817080fb1a5c34a82bb0d22282c50c852310ae01ee13d8a0080771424282805e80131a3c004808d036200ec5368a7314ce0b4403e8c9b14fa0aac6b7829908d229944fc829f0052002c04c86a507dd00ee01d807a80d308bc00d403b82ea01f4110803b00120234329864b0d1e01a40e680a9055635bc14e8019041200144f889c9139a26ec234802901323452054c0a900fa195c325836904fa0b32056c18d103d01a632b864b01520da403e803b07da)) (q (ReplayFast.packedGroup 6 0x1ea431f41f78ee212b2006c6c7001907b635f800c83d31aec00640ad813a02b205fc0bf1975076e0578c08836702cc60e41a58cc616aa0d1c6650689067634785e083271a44294418d8d1e17920bbc6910a5505d6348852c82e71a44293416f8cc616a20b5c6630b5d053e33185ac824b1a3c2f141118d1e177a085c3cd1855001600289e6820f00144ec41058bea1a8a072c14103d502de06080f8815b35ac02640858b2e006a041c1c9029e048a040c38700fb17e415b407b858e02841d382f880c714ec43c400980c6002463d800500f627945828af314a609d413d8cfd15922acc1a6821504b21c943c086e900fa071c65c8ca3142a062404d82a70052019203ec00900c601ec00289e504ea2b245828c7b14a60d3432b864b06d22bcc34b8693076e2a441d388ae80f705ac0728c7b0d2e190c34886570c961a54082827504f60da403d81c7197202ac0b08ca3030e0afc0c4819d001e354c1a2805f0102297403e8a0101060e9410387350d2207040428c7108c6119c21c855b159a0d34426408581362872041c6430c961a4c108837f0a1e1a3203ec081158228b45058aa715ae35dc01582a5042a096439287810dd201aa03dcb0d0d261a5c1db8c7b0cae192c1b4810502d6039467e8349087210ec08381c1016e0234043807b150a2a0453f834d1446364c39287810de61b24042809b1ace02e4056407b838233f463d807b0346042c05083a7010a31c4375829f0f7e354c688870f0312044203dc07d00f6020c1d38a0118e1020e5058aa715ae0a9404140b799fa041c3488187016e030c0928a8114fe28941a68215005609640b1c00d15761c92092c691030e030c6518189038233f463d810b01420e9c0428c710dd60a7c3df8d530e1e04460f4812f144e0a84515410b958228b45538d77042a3264079410798f6290c5258a45036e02841d38c71053e0a846a98a48820b05ac0728c7b000a1a5c34989d913aa270c08382c703820edc17a89c9020a0e9c6a9829f18e210e41de4107838e328c0ce8189197231ec002869113aa270c69689bb137e0b1c0e08027020e019437187c10dda02142338c1313d5041e002829f0546354c4e8410598f600144ea82f5138627240e083a7020a26fc05c812f0216074c4f58467010a1bac37787bf0f5e1c3c37d81ef020e04241a385370691042e0028c7b13861a44651818903d21c4c38a87af0f3a1bec3788109010a12ec23184670abe27aa082c00513a2275434b86910d2a068c06189bb0576317c151886303a614744f540f3817204bc08340ad80560032054c68f1abd018e13e8062810700a4005407f878a0faa03ec0a10132282a004c00904ea018a034c40309c5018e00289ee8013002453d403b806e3032004cb0d0d220024609803a809311fc2e9403b80c601245a5400980c6002434b86570c961a4c1db803b00d22b245798a91074e0b3c59781d706d202b452940698076002403481d70cae192c1b486930d2e0edc07940698012018c03e8a1080771a4c34b8009076e018c67e81bd000a1a4401d89e515e62cd454883a7014201a41678b2f00fe02a42ad80830e2a1e743788739010a181455640a988c6042a03fcaf31522028434b86910d1e28540d5807b031a0244419855b0c16158454a406995e62a441d3800513ca1a4c34b83b705d6041401880a30602049201dc6930d2e00241db806300d200ec03e807f01522a6a079c521069102a667e81bd000a1a441d380a101522b4c4e7895508ea156c6528082815302841d381bd0d2202a423480850dd61efc38780f30216020c2ad410b8d1e024414c829f18e103ce0de80a108d2021437787af0eca001434884750abe12ec67d89c319d233cc4f040a981420e9c0de80050d2227c423a855b0abe12ec04187130e2a1ebc3ce86fb0de202142328d03017e24ba041c561014600c40f7812d059901fe29a8cfd037a1a5c34881ab00f602442ad855f0ac212ec03f8a81153a1b6c4fe809b010a33ec3778a430f5e33a43b28cf3151901fe0de83a70142020c501818d00fd020e0de807f031a287c2348cfb010a27d43778d190f5e0f042da876507f501fe348868f04bd01f6004806315361a4c34b83b70d221a3c1d3807d0a42252c2ff8cd1129901f65a38523077900ee67e81bd000a1a444ea8ac1150a06cc57f86a515f201f401880a308ea156c2af84bb007601fc0418ce9149635dc05f8c990221020e325865515e2138c2da8cf719fe096a03fc68f0426085414d82b1154d01f60de86911416026404286ef0f5e1d9403d80910abe12ec67d8a4b19d233d203dc6970d2a1a3c658829880d31a4c34b8009076e018c1758069010601ec03e80a3060101f600480630d261a5c1db8069035601f434a82bb0a42082203eccfd0d222a0c50383a7031a0a1c297883080f7001434789f113a227242eb8d7e80d31a4434784131551018e00486970d2a1a3c03182e305320a7411182bf00d202946a080090d1e018c171829d00d2084c00c801119fa195c329864b0caa023c0e481cd0c4e0da42d8807b0b9e058c2708c0a80f707340e48005139e305c4f589c30506096c05f834d0c0501a603182e30d1e0a741098299053e002467e81bd00d22b245798a91074e0284638874f01e501a6004868f00c60b8c14c829d04260064008829f19fa194c3258069010e) (ReplayFast.packedGroup 6 0x1dd63ba87ca8ed30f943b441818192060247bc0b309451d063a08c4491df1e5c476c7a10c5523a633786010d4d238e4c98601131923862ff8609131d237e29c853b12c9236627684f712b5231e259865e917f139c26e81170a311b8e33086e28e631cc434448b586160afa3bac7750f091d0e3008742916309240b5488384920692428c37d0a251f1627687f88f830b8c3114001858e00021adc15906b51efe33787c481cb0274072418f8382063a1fbc09f07ed1cee05888508d7b00a435e43b18f7e1f02157c6a1055d0b6e16d873a813302841d84027804e026238ec2e70e3921e61c98c4c90c7025c6b446bb8bd21aea001c1d300050b7e16f8bfc90af120c429c2e3012521461da820e909b196c2e7483f8b1617a40d245d1836a04d42e848378c621c8c3454833854201ea310c47d05c61774310471b8ff614c43e8401f803e1c6a001c0d10005043e64b810e9063085416882588abf00cc2af482d8b2a006a36ac6690da90a5e1e28520844b089414b471b812e1c6c026461f8bd6165c22581108c3b1874048861e8def15fc37d86010ded13be27784f513051dee335857f0ef61a1a051c5b5014520a6323864109cd1b5636a86a6904b1c7c12d434f836a02841a7481585e60eb2409c1c10ba11fd60da80ac8a4f06d404e85268133065404c47ed843607b204cc09900cd1fae2ba86a28f9b1c8c3154527826a149c02647c78bde1da23e2c6010b6d1f0e30083930e851f065f1841d17cd1efe20c841b17c91ede1658cf88f6b1cc43c247af96ce105c5b241ef826e06d40f7421f8cda34a4622421d843e087410447ad8b1206923d4c6590c9a138a2e8c2d11b390cde39f83368b9b174432685cc8f4f19a435347a5889a0442373c2150dcd1e7e39f83328f3b15fc2cf479b846e169228fc31d0a3d1e6637086fa8f2b2e6c5ae8135175d1e465e38be90b6a2fba397c393189a1c861d4870d85aa1f3a37ec38b0df91b9e162834a8a4b033c06281a881470b4c12d40318062028c02f42c389021032142c6190b2217220b8c08b0112189a001c525030d0006151800302e2000400382c280071c34441872f0dce0a14001806485870b0c390478d888a154a3c0c1bf0d151dfe1c581ab035e030c0c3477d914a20fc06f87fe8ef71ecc3c5859e8ee71adc61747718b02167a3b7c4af02e61bac27342af8b1614a415781108ed7113423047698b1205ba2fec5fd0b06176215dc38b0bf201dc15d476787260eaa370c6e10f1d1d9612282b48ec709340d24761863a037c19a475f8cfa01a23adc5810b411c0e33b87028eb331043e543818cca0e023a7c4af02e91d363328c54845708ac116865e8e9708540f4474985a2071468247438cde1aa239dc0b10396024a39cc0b10e6f0734049473589021042399c223052900d601a805e8e631f143d8472d97da2f142da8be68e571694394cbf90d0d1c9e02184388e4b18b4391c6cf0f711c260df8bf086b319ec384435186a218e41ac47218546019462e82848e3b171413647098a0e1c2238dcd6500c91c662fa816e8e2b00b4073471185c2024a387c5eb03390e6616d83988e17033c0c347098d62310a383c08b0112188a095c1cf019204aa382c4d30e0311fc20846eb88f21baa37ec077035d1bee2bf85a08def16e414487888de712bc0c940fd818605fa07bc0fd001e03da378c5ff0d510abe17182ae8ddf167c2be81108ddb179c35146eb879a1032374c077057d1b8e35786a28dc30b3c19946db83ba15ea364c44d0bc11b1e2fd86a68d8b1a0427343158d6a0c5431b46c3863a0e4c1aa438187021a8a35fc44d02e91aee2c581108d2711340b9468d8b1e006a082c663020918fe35a86a2837f30cc1d541bd840a07d404941bb837a06ec0df41bd837a2e4c0e18baa837b07040de81c5172906fe0df81bd173d0c060e680b3060118be64e86e08c23164408845538aa6182e25781728c07073c064817e8bcb17e423045e3819e05fa2f0c4af0a9a05ca291c3c509b6148a294c5e90a510d6e26c8427024e0d6c29045df80ee06aa2ddc02300a102162cc80848b5f16ec2e0865e86b70d6c1b285ad87a20f3c32f418f869a02e46c6818e8b5711cc20645a988ea10cc251456f884e10422afc0c1029203d22acc1d7024514fe2f5818c8a6f312c1d4452d812e35b2295c1d90a5510e621c83ea8a570ba461045298b160632293cce303d5148e23f840a8a4311cc205451f86661cfc3a983a889bf0224043839e897b0bd465344ad89021562255c6650cc20dfa234c2e90c49118e2f682b68573030409142b585721a8415a44438bd61a8a220c5ed057510ee16a83aa88730f2c1e4865e817f013464880be88271d1439e43fb858a026c01482a719b500fe01f80f885f3026c1628029042a0a9c12c871f196e348c399806505f206241d28c2287f312a425543f7858a30c21f7c1b518d50ef626f84e087630b1c55640f3836a03ca1cbc2cb1a0d0d9e3db877286931edc3b443458f6e1d22181c7b70e010bfe3e1873085fb1ebc3bd42fb8f5e1c6a17ac7bf05fd07a63df81e885ab1d6c3ac42cf8eb61d0a166c7a50f310ac63d2879485571e943b5428b8f4a1e32104c7c704110a263e3879083ef1e740fb42878f3a1dfa141c79d0ef909863ce871483db1f040f6425f8f821d7a109c7c10e3108363d6863e8413))))) (q (q (q (ReplayFast.packedGroup 6 0x182c4ea4633835e122431982eb03f9114e35d845287d317bc1f48a148d7717bc2c5816f062b069422a86ba80ab17bc33183850d6a0c5461e86a302de117422a8abb00aa0022457c67f04d61e6a000cb7b179e2f545d68bdd01360002305c60b115d098e131822e8b87170c32f4aad870a081c0d749a7941620342c78a47082614d407f8aac8aa705cc0ba855303a6024a462c67f0b9d163e46288d68487163c12181a4838f071c0c3403f835e06ac061803e933b010407c42178912085a29dc99d0a76269a570c4b107a928ae3408a2a95bf15343794add8c260672463c67d118d2b2e16f8aca95b71a6c0d74ad981de011245fc58f117d240634d863688a72404244845295af2b5c5e48b77054a2ee256bcad705420a9c5ba4ad796e60a8c5db4ad38e9e05dc568c4750ab922be4468955115d2b362f7845502d52b2e2e68a6d02152a0e0be8a8295930b5c14c4ac785ae0b740ce4ac585ae0a52561c38d17e92b065ee8ba5178635d45d64123839e03240914abb835606bc55d80c31a7a010400483c700352a7e54f8906957b2af45c18b51026a2e0255fc0b902112af655e8b5502762e6255ec12f02622d6a1cec39d09c52aee00c80150d22061c63b808f156f369c00448c5919a13dc462495f92be05d2559c47f08192ac633986c2955b13a427284ea917f193432c88bf00352aa60ec855b01220e7a45cc8b70a5e22e235dc58b0bde1aec0c68223152d0fde5b48bcf17aa0fdc5e14aa797662f741d38bd48827263420986c2954705ec0c948fb918623ea16cc2d90b95182e33486890daa1ec429a8bf30c1614e2540ca8111d52a7e27b88fc953b2f445dd82a117952a6e34088c6952f063430a8294952b069432d858d0b1e068c548c0ed00352a16192832700350cae194832a93372fb45ef86a517d50cae195801a91bf2a144fe453b8a76266a405c8df101528ce4038a3313052a360be817494fb29f44a24a8982f203ac0f881a6940f1a04259832b0cbd23c647886a68a7314e435349738a6a1dd229cc91f117214e445b480d940e2512405c9670a8225ca404c809101a150440548c38726230a543c17b02e92a0654088b2818b0314063865e91bb19a446e491d839a15720fec1fd12392a160e681a8928f08440d348f1928e23c2441c58b0bda220a036c1bd012601b43bf4a83896e064a3d3c5510242139a3bac7750f4d2a061c98c60887b10f42e74a7f89ea201253ec93909ea1fca53dc39317e929de3f084fd113929d643484fd0fb129ce27e87f894e321ac27a87d894df21ac278886894db19f42e54a6b92e2201c279896294d3040c427455989c6156426e43a18112021c1d043c5878a103a533c5810bb1299613d816894c70e4c1d4451f85e6147a476c78b11d92376338867311b9297e1c9843b123d297633c86b10a1e310a52cc497090e024a52bc4e70806146222cc4590359288633e865f105b164c41644c98b2a28821d9c3b309911cc6334873094a713b44354a51847e092c00d4a4d8496068a525c68b17f21d6a110c221050e152a390c2f30e41292603981ae948708dc521450b8cf6142c62840638a72018a523c879188e2632404c5390a7620224a3c539128d29162c085da82db05b43184a2f85e6236c51783a892eb14bc4ba4933890a24ca521c31d0f31290627084e308fe156a51fc1a9035628e601c80f8946b022c2ae4a3389f2258a517c6cf0ead28b60668126945712c432f4a298bfe1c92128c0f104a2068a513c03d035928962ff891e94470bcc31642ef85e20bbc1104a1f8cfa287a510c2650b9d287e20185ce92cb17bc4b24a1d8bfe18aa50cc03704fd2856127816a942319b433588d0941b0f940b74a07940e24f2505c8ab114613dc44e4a0789ee24da4afc47b0ab9236645188a18a5e2282275c95f11b213aa4bcc52f12f1257e4b3898309e2257a275c97109d6258a501c5cf0b9209a43114a0184ee0eda4fec1a9035a0294108438f871e11820f5c0e7191e07aa4fcc66918b127d63e68c4e93e719fc13585890b95251e29d894693e31c8435447258e4a1e123cfc6010c551e6e2e785cb0817120420547698bea1da2395c2370dc319a43c28bfb0f6618ec3cf4639846e1cac3cd86390dc127be09184e693d7037c0f0859a93cf19fc2ca865e93cb00e40538078933b150429c899c93c32fe434249dd8b1e09040d249d98cfa197a4d4c2650b2a08ba384c0a10dcd158e1c987090ad2158c1d5870d18991c261c98bf10e121ec42b28bf3189924062f7890090db21b4297886e907720ec2978531107920ee4b985331075147e11b83930a3d24ee17689a8926b24d449d49d592f614bc4c149d18b0632044e649cf80860faa4e6c6090cde1a9a4e4c6410c8a17224e2c57f0cd62fea4e1c31d0cea08224dfc53313051a360b581a507d21a324ddc533114526b605c834e92ab25545f849a983ba0eb24d2c66b0d0d266611b898d863a0cca4b2c2310f59160e2c186090bb11d0613986368b370e4c3a043d387a6166a4abc67d0b9110ee21d87ce92ab0c7462b447188e2128a2e9c6790ba522d61c188b48e130e4c384494d83a20e7a4a5c017002603e249ac52f127924ce2498092925f198435886a2925b12c400d4921861e0afa48fc67307261aa248ec1f10125246e1e98452922719f426e490187a60f1c0b748ff91d2) (q (ReplayFast.packedGroup 6 0x23be331807e9187190432381cd03921382245c6990af6154424548bf8cc2199443ec8ab100e037c42348258c8a190432384030b92173c27184dd05ce075c499480b8c82191c08c84e1039a05a23a4c6410c8e0ffc23a84dc89831d240b4836f025512fe26084bf164519fe33f836890130bb410b41a18342006a3f6c48308f618423eec6910d450ece33883b30d5507ae05c81b503d5069e2c881a68f8f1c7c3b5cd2302e11d8e30986108eb30b8c06647498d3e06a2396c67d09920d5c00d44cb85c60a72208c47308210d9e1a2836706aa18f4265470d8e1a1d9a391c0b30af506460c88a61032a27da0c8c191031627ea175c2eb0c611bde17486228dab0e140d546cd84560a5235ec3a501591aee1158c3a8d13109414b43c1878211941fa4667886e05ca317c1d302fd0b2e0eb812883ef0b2c0fb46278fba29a443e4617871617b4497460b8156072410845d98252049c043800f00bd0d962f4836483ef1fb4412400d83ee00322d3c14b0ab7030409343578b26101c2e743538cd61824353410986a60d5c0e081088aaf1a44371453b8cba1944270453994e221da0b7c16f08aa2a5a228c26b0cfe16442e542cd88a205ca145c5c50869085e2c0828b059a085c2d044e78bfe2b0c1db82ed0e4912e647785d8882719cc20944538ce61d6462643f786020fce23984dc87bb070c25f8abe873f11941e083f2845b0a6414a822d022103962b381b901c90e761dd841707b903ce013862f01e50e3e2ee87c086cb162c0ce4361813e014218ac62d05d71c8c3434267825e0eaa128c58b0bd22832121c46b0e91085e522823105020ada0e5c5f30d6a0c4431b41bf84560a720b1c21502c620c20ddc66f0ded04560978114834f179c56e41a580ee17920b8c09b0d7905ae2f5876a823b17dc1214115836a2afa089c03300bd03461c386a2819b02cc6a040cb837e1a1a031c0df18b101562c48762806b02340478622800317bc0008389049a069432d8251152900062f78001071601dc124892080031254089805507d217bc4ee80010f8e05ac0b7865b0c9a16342d5803500c6006c54184750aba075c1bf8c5302e1018e28c87a9071e006a01ac5ef00021f1c089805507d200d403140c987622daa031c55709d614644058bea806b27740b7858d003616ac28c806306fd0006089805507d217bc4ee83e3003600d432c858b0b12169c000817d159a05d2031c11f0f5100061bf829b0c9a196c32c801b0a32032c20780c90002030408e845d0932251a000c55709d61464000838d09be0d7402f827f05da0c241cf808f0c4e2fac275853b0cd21a2436684528003155c275851903120da40dd827308ba2b5c000806310dd0326326865b02f20324066836909be253402f830904fd0336133821681970dfc08f84e31566138201ac0350bde27741f483e3034e006a01ac113022e17bc4ee811507d2015408983e300361464331803505d619f41c784b309ce138455480090cbe0cac1bf40358bde277406883e900aa044c1f1801b0cc600d406680c101960dfc08e89fd0d2e0d9432f403587c60d842f7811501a206941f4805502260dfc19580350c9e12e40b8827703960234174890113f9072e1cf808f0396189c48081a882e309c41b440358bde069428c866302e2137c01a8005062905c62f781a50a3217bc4ee829b0aae09dc13d8271068e18a41ce853902e20234108880b07ed14e61ce84890c4d0fde55383f6873b155c28c899a86c317bc4ee83e900aa044c1f1801b0a320d841c7c11f06fd0d86259866306fe0cac340839d153506861958a9a81a3044c0688117953e28ca068c5ef13ba04541f4805502260f8c00d80c301a2033c0648179022e14640d082eb915e0dfa0d0c5ef13ba0a6c0d2866306fe0bac0d0894d1a960c561b0865e834309dc0d042eb8bf605c401a8211157a202436a87f083430bac10b411781a203240bc851914821a041bf41158bde0c52089c3e90bde27740d0816f0cb2196c2c6872d0bde06840b7858d0cb619644ee86bb00aa0fa41c7806f003603ac333855b01a6045408b81130a22155c1cd85ef02d6277414d860b0cd2313c3d88bf30912024c184853905d709c4175455b81d617bc0b7858d071e05ac1f481790192067c2ad851114c9156e2c687c7091216ac2ad88be83430fa42f789dd07c6068432c865b0c2e1cb600d80eb150605f40698175022e044c222855c8c2f06842d383e30bde1a34333861689cf30d461484e68ccf03ac326865b0cb213a42758117148205e406946178bde06842d383e30d1a16244ee86bb05360fa422e84890932305454480930ab60c2445f851115ae21b229cc5fb0a7223c2305c53b128a230c5ee44598812185c4ab44538e5a2524297894e83430fa42f789dd07c6006c0d280550cc6114c0d081a7896e05f422a817483431a6c22c85110342155c275851101d604b40c4836f04ee09c41cd863708ba17ec0d3815115822a0429d41a181d603240d08a6488b31154118845908ba03ac08b863309662a240d381651481116625986970d3605e40678a9b0cbe122424c8667012630b418489a70c6e17ec305445387d217bc4ee83e3003603ac22984b702fa11640ba46338c9e1944069445387d217bc4ee83e3034a1aec02a866308a60dbc00d829b0736002435180eb04ee09c422e86328c17) (ReplayFast.packedGroup 6 0x13fc4c886010ef20bf4337857f00ae07b402d859f06da1e243c7894517e60a2416a82f7075623a42db82430b71016e2bf866f07760efc3df87930f161eac19886fa80af1984331898b063e062a026c4e9104a038406c849b082a198c32086470f0a1ec45f9804d130a262447480270a6a161c2c284dd03d202943ae83de809b13a424d8825001a1cac026890a80a71e143d9878b0f6219a42cf8bfb066208cc10483bf187101363c287b9056219a4322869d0afe009c43a804d07da0ffc2db85fb11c2264c0ce828f037a122a026c7850f622fcc32286410d3a191c26e87a70a6a153c2a68775139a17ec4c9819d051e01b2013c7b117e61ee415886410c8e1efc47483ed0a6a1372006c00709d2198c32086650c8e1df4013804d001a04f445f84fd09f6014c06f8835107a209424d8841108a15fc4d286010f721dd415885350f7e0fb426e4053917e0d1c33286630efa207444e88a301ba035c41288a706da1e14335857f11321ecc3dc87bd0f160ac416a83ab093622a430086fb0f7e1dec2dc83bb02c5003600386650fc2001c01387d1009a13a400688250fee09ac45f80db01c60d1c33286630efa1b8411985b10cc619041ab8acf04ba1c7c0f683d916320fac01e819b1435003600387d1117e036c07186650cc61df4400866b0afe1a1c3d9878b0df61dec19882330f5614c4006404d8cca209c4478007117e009c33286630efa13a4330869d01be038c06d87e506fe013402987f713da106c20e8b27163223bc22e8043116a18e453a405389d2001c33286630efa009c45f80df01c6036c0268415063a19b44f680530dae32743438d2b0f6208c411b87450fb20424185825504fd013618e866d0d3e1a7413e827504f62b3c55c8215046e1f6415f8031082a2094400857f0d0e1dec3d987ab07f200361df800c804f19943fc883901be227a003c379004e001c02b804d11de198c1f583c7025a09f40b0827502aa2c9c5988afb15322b3c52d8465058a26b2026c02700ae016c0038099025a13a434c80e504fa058413a827b02aa2c6457d8a99159e2ae452d8417058a028410a80b9022a2c9c37c86ff19a6076c6918c8d190a1c4c2b0857b02e21c5412d81ef143606242d88079009a1c02072c027000e13a433186610cca256c4b1889d126e2584370872b046221a4026c05b0c821a7c34e864704fa05840aa8afb056e2a6427184e1074e11fc58581d90e21009e00389ed004e013404bc41d163101360268473000e27b404c80e7025a198c34f86610d3a199402986dd0506258c44e89610a021584370872b094608c44348095816a0752026c00713da009c073812d009a014c36c825f16320e74593404d89d20ec2013c09901ce04b427486410c8e0f5c01381510366138414b809703f21b5c20d8c9d149e0f74591402788ba0f5c096810d0836013404b8a8b141e1b646918026809b1a7c22e80d5035e13a40b48455025a1a643238473052e148c405857b02e6128c0c080950322013436c86dd1a46098403389fb01ca285a086c69f08ba03540d784e902d21154096864700a61b5c36c8cad1a46043414b8523101605cc0c081911069043610780270219083e507839f142507e627486410c8e0544271895a812f014c026841b012e2c4422e8a0e81cf00844f64007800e039c0fc418b84661e62095c72b10dd039e02e80d509d20dbc0b486471532039c0c4818b14f2073c09581810426136c22b817281cf04b420a805d13da008402986dd04c213a406a816901ce083c26d821388ba10d2107c0d509d2130441c41f980ba001c20a812d13da008402986d91a462a640138a1a821b2a2c1cf8a8e81d31cac40b40e79686039454c40a5884a2c62003c4e90c82191c1f9800702a2138a003c48d004212341f9840306de02640ee8415025a198c33280530db21b7464682130506140c50886870f661ef43c582d5014a229c454889901d2229437d8815000e08e2052c05d01aa13a41f983f709b6100c1b78415025a123402986dd0506140c50881f90d0e1ef416a87b10e8a1ecc39f86d9191a1b5c64e81dd0722202c52d80b9021a02940e08abe814b0c74331869f0d3a0d5405c80e703123124107873b066624fc0528231046e0afc430448d80ba27b21c8c6610cc623344c1897f12fa24f428080cb0ef61ddc1418391005a327436e8abf00a627021fbc3f309d21904323815109c10fce33086630cca24e44b88969113e1b84015866112e2077402e8415025a27b4029836f02a21b5c4658a5b193a032c1c88abe83f3158402e8415025a27b401080530dba0a0c280418f8d3207e408cc5510af5026624a80990231032e33680ca82331984275849f09d203540c78379153220341fb86410d321a7432383f311e2046457d863709c20e9c2958b0a87e70fcc04943f78d321a741848afb0c6e0e9c250418f831e075e46186410c8e0fdc0494099893e04b420a805d091a27b401080530dae327404c818f012606c40e48abf14b5063e09686990d3a0c2431b82e305ce0ba45728acf1616063c0a88a5a813304b420a805d13da008402986df0d96123424f86290d321a7454c81d701260c2457d8637013212861748b0a83af2a6427480d502d204640eb8b430ace259a24fc4a1093e0dbc1bc86610b1e20341d0839316150fce320864708ea0fca478c27d1015))) (q (q (ReplayFast.packedGroup 6 0x2b7c301854d0a0a1a043b7854f0bc21b141e680f70bc60cac046824708ae115402286c904fa163a2e1c1ed071603722dfc393110d16f603a8044872f2f041cb8bcc8b730e2c1ac80e28b6f26ec40e42b78d3e1a5c15b8368877b209c06f87e881bb03742f0854d091e0ef22cfc2ed0c6d163e14e82b48b0f08543e38258877b12bc379860307790b462168c150f5108ae32d86510cae197411588430996172a034c67d00d10966168825881bb112406e405b8d6e016a1f2c5f907c903462fc80d087f719f41fd431f816a0c7a23ec68f0c2d063e284818e86af19f41ab438f88fa0e3a245c433091516162f38762839f073c63940098d1e192c329861d0b9e12043488c350dee00222a9c4af0aa515ae2f38a968acf1a5c55d45558d021e9a26dc4db14d5153e19489e683ab056c0ea452383a21c42289c2ed0c6103961c580e48a07120c31143e587ca22c2280c60114bd13fe27f89b50c1226da27fc5ff0c0226ca27cc555154513be2c88595053913ae2ff88ed0ee106360c6811105c618921c0c6b70701136e26d84f114e5136e3fb84f512b5135e02083ea85cb0dbc1b580f6816302c4108426d89c603042ac421b85ca09b20fbc21b03ed003611b878b0e7e00342d044d5826a04dc5a644d3826a1fd20c5c4d505950616357818a82ff05fc0c281d302e5042600a801902120faa267c0f101da20b2266c04108711306420880101be229a25fc1ab007206a2063c0c7125912863328a85156e197a034c50d00d1127e2f587a4891b27842d2429b80320a5414d82e30c3d122e0ae81d488f71a3c3764401870e2a140d143ff83c21e021fdc593080e17221fcc84501be22a21f9c4ef07e613ec4b343f788f61cda1f9c4ef12e10fb640387c50ff9018e18e806281a31a4433280d086cb17ec1b243df814231ba1eec3d7086e06921ecc5eb0cfa193c35f869302f61fb42ae43c7825218ca1e1c44d0a7d0e7e4df8846873b17dc12487ac87230e1431f435f8fc60e4c3f34331870a0eda18fc2dd0c6a0c6217ec61d0c4a11f40c642f989da24e2162c5ed057d098605a826084b30d3412c42b78b7e171c32f42898bd61842141c5bd0b85098616e8d40809f02740a0804e84bf004c02f425d8b2217742e5424389b2145a119c8fb041e1dec114c8f3072622ea107c8f5072622f20fcc4d7099e197a0f7c1210d0213820f4c7d9102e037c42441e796922c9c2da8ace83c7293c58f8a31097e001a0ddc03d11dd05be33086af0d1e179c35185350bce1abc0dd8c4309d215b40f4837106f60df41bb851309a607bc0b7820f03c61ffc49f81e703f1083e3fe893d114623341c98879063a114c3e487cf0e7e0b541af83aa83c723ac0fc81e703c61f943f087d1148e0e2c11b87d883f315ac3c1878717e60b5443c83ad11a20bb433786c70c6d05be35785e7107e162c4ee824904ee05bc31b41ef8c2616442e941ed8716038a0f4c6af0376179c3a086af188615b434786150c2607a4266885083d31984114837104d9075605781128377125433d864f08ea309c2ae81d30d7d02de02080b680ab17d402a41918e1a21e20c5c30f0c6d06062fc8c0282e3194432d85c882c7116c2bc41158bea1eb2086c651109904262fa868c81cf006400b832c81cb17cc37140e3904e14cc48340dd802e12d40ba862f02e5036e49e8533105d035e4828531104d02661c38245056d01b66b2886280a70ffc271404d9af2172a013c66d1a522632006c63b0665001e00384e90cc61984332800d0fc2227c45588a509f613f4451889d093620944548027114d0036036804d001a001c27486630d3e198434e80990ff21ffc40384f70fee2094400872b138a014c3ec4099809a01b4099813d027e13ec57d86610cc6262c0268561001a06240038a5b153227b413a827b0c162b3c55c83a5046e0fec43b8077143501b6026800709d2198c33082ed00da026409e84f909f6258c4b8898b132e20944c880d710ee0c2c0b6894481af08dc37d878b0f4218c204cc007009a01b427486610ff2201c40284f70fee209440082ed134a1ee4367863080db198c330830f00da1ffc403872b0fb101b618786630cc204fc27d898b10ee08dc4f68279157101364838007009a1fa43308911027e04cc00680d509fa19a43c287b10e8a0264556806d0d8624da04cc66312c21cac03b886880db1a7c0d789ed04fa09ec13a8a5b00af2bec55c8a1b05f22b3a029c2310dd1013600384e90cc6198424d804d0ff21ffc4038805104a2004013c57f004e1e12026c007001a198c32286410d3e198434e8665026604f409f804d12e225a43958a7100a625ac52d8a9913da081410381c904fa09d413d837f056e23142e5840110a5014e003866112e2198c4b4872b14e226943de82d500a60bb418583ad14f9014e33189690cc225c44e28231000e1cac538800d0d3e1a74374404d89d22094099849b082a0034331869f0d32013402b86690f0a1ec43a28053130a2344395831d06aa1b0c438838d12820c2c6ae40538f0a1ec45f984e90cc61a640298989119e23a43e18535127e016e103857a80a7038406c857f00a5015e07080d90cc619844c5899709fe264446b877700ae07a411982570375015e2bf866f0c02016c2cf87890512270c1e185b6809b13a424d8661104a038406c813d082a198c026898b132e) (ReplayFast.packedGroup 6 0x19f41b985630b2209fc38e84a1008a1c3c03a82de84171f443cc820b032e2e2a0fcc39b0f1e158c2c8868f0cfa07e432f8bdf095e185a3a0c27f063e17322d7c5af051103d61b987710cca0dd41b988fd0ac61a3c2c8833d0fe603d41a082c30aea03242398521185a197c257839b0e822f7a346c68d0a2d1dde3fe89b08aeb15d4221456b91ce040c4d1435f8bd61faa12dc2150f8e096a0e3c5c3072d00f61c48585007a071a161c37706e60dd408b85190eed08a637582c3003215aa107c20f11f60d7c114879d0cd213f44f04847958e0c62420c77107361e3a2e3c61d0ac60e6c2e347ff87361dc45eb8bd90f1e105c2458bde872f1ffc1cb483d89b62f7a41ac43907d6193414d482f82d620ea238c47108c1171e47d85c6880b1bac16183d1080a0632416c7071029209626d881f8a2e2f7a40ec39b06be2f7a1fdc40707f5206e47088e28feb14445ef429b85361fd240bc089011618922b5c5970ad50f562c983d4902b0b7418c480b85be173214ac5eb0a7e0a5408848098d72110a3ffcbcd17a60a8c5bc44438d1e110a309cb6317b2106c5ef4585950a0a6c3ff42c3881a0b0c37580910459069e0d385910b0a184c565456b8bce15ac0884807811a021c18c48018d72110a3ffc65b0fea2a123fec5ff135d1fde2cb87f5889614fa396c95f03250fee063872d0cfa1ebc39183fa8ec717ac0ce43b1971e1d8c5b540c9876203223e8c7d109fa211a3d7c68f0b221352346c68f0cfa16440fc85ce89ab231c346801a88f729d443b42fd96de13545b842e38d6a11ea094c12916d5067617e819c852b0b8c14a412982522e3a098c411019104a6098812881eb005c00980f487630ec43d741ed83da211a21fc091087d1fce02084d7002e03d230bc71b09fa185a0e0c6690bfe07023f6c5db0c160b5c0df47e7889205f400d47e38fe613ec49e45638ac622ca3ecc2310dc11e96395885c8ac724342b188eb0cda1a1c3d88bf30f491f160cb87668ac712544758563120d1e9e5f98a248f4b289448747a1913a13c444f41f791fa13c448140bb817607da34bc6cf11b513b644f84ed1145199e33389608bb3206c29888908003124400045a78a26176a1fcc3f91009072610a8bc482532e9c09485a70bb207245c78b6b02762ed233bc60114450e0634884428457192411542bd8d1e0e02054c6970d2a0afc05482bc86cf19dc1b340638cda018a084c011021113d627a89908d7731e435d41d78166075a27bc87710d213dc43747998fe613f449b40958bf202523c9ca57183d0f561ea864f0b9d1e3e5ec8b6308322f5a3c4c2bf057a0c1414e4787891e1452265c4cb0b991e0e3c285f30f710206421827301011dde1cd87768f030f9c3bcc07300891dde5ef877191d60e4c45944cd8cca133452684388edf0f841f384a08ec704c45d3475d89fa1fa23a0c4fd0e351cee4ba89228e6f241429789068e4709a438cc0350a0627ba38ac10315611c4e53f896e8e23233427688ca8e1b193c32c8a028e0311dc31146ff88061cb21c8c5ef0cc60e422acc65d064e156237cc3fd0bc51bde12485da8de708c408a456788ba159c12746ed8e7a1d1461b46e9919a14cc410466789e225a22c6c1b907bd0f8e2c683e30e31160e0fe81ae86bb0d7413f424f8d6e3002120c24f0482006a286c5830a6a199a029c50d00a50be617c893c89eb25ac27a88008dc714bc4bb44f9895e13e2116c22d02491b760438a348db71b6c1d546c780862862362c82d07791b0e06389d88d1b12c4510405b8cd2016c1c6833105da0baa0f5c12f03d5177611885dc8cd71cfc4cc46198716177a198c6b7040e0cc22f9c5ff0be5184622b81ae8353073c0d4405b80b61ed2293c6190c36024a23cc0230a4d0a1630c828508f2184229ec3050a7918fe0e48128838f071c0d646398636182a319c98d188a08c406a86fd1276176a318ca4b1129182e1c5860a8c5f099400d45e184621782316c00d0f41185e41a853112b9182e2fc8077057917ce36788090c590d9603b81ac830b17cc0c242cd862a0b3400d428185020d92301c5ed0d45071e0e381ae8bc703c454843818bd60e0202dc53500b50d8665b86d706c10936126883e8bc30c3c2ed45dd85da176e1c580770bf20afa2ebc15f0df9174e24f86590d2517260208a268b8f13fc5f045c397c22f6c2eb8bcc87e7294c43740d38c8e192406941a1945606821f6c3f307d916e61fe8170877b1a4432f8315896e12d400d415182a2138212cc58b077a06320e0c6870f661e5c18a82a10bb5043e0e0834d021e09622cdc087011e128a21dc43b0e85163e328865b0b95098e148859904c5153e148822e83df15440f744df969e04e45bf420b875630cc3c241518af605440e4820a877b186c308432b916e14c440f431b847a091c00d42b78b8a103424d862484171c8c105857a833306641c580d683db14c44bd4199870623ac0f685c30a120e2c1c38199056e0c6c1de87e08637037c44742b7877a206a0ccc387071607b456f85c309d214240cc86030a0a209c3f4888f03c215342578c4f0b3627e43de88b306360b5434086c507561dbc1c682b683330e2c2dc81ed0b8614241c3887d0a0a03dc56f86030a9a17841c1837f0d021dbc135832b06d2137c0e8820b08ae2db4423819917090cae0f68509070e12bc34f86970716)) (q (ReplayFast.packedGroup 6 0xddc01c4045808a17b41c3868f06ee0dd4332806b01161fac28a408b80d60114002838706e60ddc3328505101101ae0228245000a028c045827304ea1714109806a81170114122808b070e068c19380050bda1944142832506e60e6c2c8810d07fa006c02c83870346194432e876f0b79029e32884030ab1028e022824501160e1c0d18327064a19442c880050b9616e4139801b00ea01aa04cc5910e1e0b7c2e54045800a02641bb837501161e1c2c8867d080613242e7829504e209d405183e708ae0112051c6650b0a1eba04cc0a30c3617ec1b98591000a0ddc05380990e661dc41e180a880432efc5c48bd116c22f2c01083610f6d02a65fa81ec814f164413282750b8a0a5422a8434813300142c88373091e02643a08d3f085e20ba051c08b0b220dd414d849f05121c3c16f825d0b9a29b4051873314a202340c183c6814700141b980998bd610a4249884704fd022e1bb837306820014032c66500731a3c2478800805b1c4c4cb400586ee0dcc00285c7058600b41c48375007200c413d81d5035e06b40d181f5040a1c2c02f803702d500e6161802d06ee00141b983750072019447e868f07121994266839b07ae083c045861308ba15dc0d74065805a0e24161803906e60ddc00288fd06ea01941cd87710b561e3a032c59700ca032428b85770c222b82032c5970dd611cc2f5818c8073001447e803909ae0f2c22585eb0c3e00f623b818c807300b41c482c306e619941cd877116c62f5c20e820a805b0ddc00283730b8e0ddc002837506e60cbc01c88fd007a00c413e827b04ea0e6c035802d07ae00dc045820f00be2f645de8b7917a62f0440b82150f8e028c5f0402d87361dc45de8b8b16f22f4c5e08bd7005a0a9c04d821504720bec372819b00c900f61b98377000a00e447e868f0586199401e83d7013209141c385ed03460e6c32d80a704661fac30940a78dd612b4088409986e60ddc002803911fa00f4161837507ae23f41cd820f16c62e2c045861308ba15dc5bc8bb1032a04ec3ea87d70ef61f4a045c3c50bd6101201ec039000a0dcc01e8245070e17b40d1839b0cb61dc43c786eb08e6063201ec03d000a0b0c1b989ab090e004c2068840807b23f400282c306e6199404583870079022e1cd808b0ee21e3a045c5ab07a20a6a01cc1d5068200141618375014e09cc464808b007226ac2f68098814f0d0c002837506e609fc05389e5055a0c143b188fd0b2e1fcc2d587fe814f00141a082c306ea022e33288fd0fe600f634785eb06be118437580c8800b0b0c1ba837706e616c4002803104fa09ec13a803d0712022c2b181d503460e6c47d858f021a120431182c117822f4c5de825b16f1022e1c4803103aa06bc0d181f5040a149c2c7403d800a09d413d827d06ea00c41bb8373007a022c053838704561d92053c00504f60dcc1bb837504fa09d401e81f881170dcc1bb83750586001413e827b04ea00f401880330682017c044808701160e8438380950b9a158c2d888fb01fa0a64053810b038d029e2b188fb14da2b7c48d8338807b00c401e806b870e0b1201ec68f0cca075401e865d0ca2163c30d86cd006216c41cd85d50ee20e5a01ec68f006219940d186a1007a00dc41a403d807a0e6c3468771107900f61cd85d50b6219f43b8846104ba0e5a002c665014e0e240028245007a068c32e86570ca21fb40028245014e0e2401e81a30ca20b0c2f682850bb61bf40fa853c807b0014122829f02520b0c053838903120dd41bb83730cca0cbc19e80f109ae00642c985db0bf201dc05484d504e615e43f584db0ab620743ca82fd005201ac37282fb039208e2002c0050252029c1c482c306ee0dcc332803d0ac623ec1cd8107096100f60948005014e0e242c8829b007a29341f540058252029c1ba837706e619941a1833d01e203b426b810907f6145c26d80050ac60e6c47d8bde800b0dd41bb80a70cca03c4076833d068604a408484d707f6145c26d8005079201fc1b9861f05061d02258c45d08b615e40d7403d864e0c9432d8295089a00f2094c0a707120b0c3328129048a12c40d1865d0cae19443f683890346195c33284cd8bda15e437e44b18252091405382c306ea0ddc1b98665067a03c42588563073623f447d8107099e1e3c41284730d86099411787c114d912c619e82450712199434785910bda23f43f580c908be178c2d683cd0b82044222fc59104ca153a0fcc56303f10f3e22f81ae82530dcc094856306ee07e647d81f88253029c1ba837706e619941e784b1047e092c138833b0f5e1a3426d8129103912c61c481a30ef216121e7c377014e23f434783750cca0cf4258851701ea03241e783cd0b5d12c619e83430b221a3c1b986650cfa197c25884cd04ca178a266c27f063e29b2115c22b034512864a9839311c9100629e827e8673170c4ca40a786ee029c488420b8aea2f7a0fcc877132e28bc4a240f58a2e148406440a781ea0ddc1b988fd06ea0e6c3b8820b103e0dcc1bb837511fa03d41cd87710416158c05385eb05861a3c33281f906721fac5ef41f98cfa16443478665099a10e41c3801108aa0a52053c0f506e60ddc47e83750cca0e6c3b8882503f21974192833b06e60e6c3b8878f080e102433e85630b22185c1398a6d05ba029c18c85bd0801029e05380450941185e3c784070812) (ReplayFast.packedGroup 6 0x30c4ce40158b3a022c00a8081019a17e403b88b504621e143d9878b0eb62432066c20303e617e403b830b116a0aec1478093088e069424280cd0c3e273a040c08b002a01dc2fc808080b700443c44015802a04e402d812b02c504e63d2889480b7022c02d86b50be20e14341849106f202a428c8b3d16761a8a074c0ef1491021e3f084fb1145005602d8139011600540f981ff010e06542c886590d261afc0cf812302d606cc1688ad0810f022c0f9805b032a127c3ac83c2802b016c09c85eb002a10fc3d180870cb2191432685910d7611a40cd8124810f03a421f808b032a01be2f5844d093e05dc293818c802b022c0b88015010e01bc1bc8182802b022c0b8801506f2016c04581950cb2113435f8a8702fa060c0398084802b061c045805b070a0de40458195089a127c1e1829510ae00540e98a3e830f0de402d808b0346061c0ca8177889a05ec0bb41a38cb21a4c0cac19511b1061e0458171030604e40c3419b889a236422681958e5621b20c3c5eb08ae14fc14a8111052611dc293862483072b6c36a80c3133a05ac0c34171870a0e940c48443076e280413e837915322ae458589ed036e008c05684d30276296c51d8123018228fa09cc05b01160e14171868309220de405480db8a322cea02dc08b00b601dc2fc820701030e141bc803f1169016e24a808b010213a406d872b00b621d206dc4e900b622a2040c49501b6020434587b3001a05c2040c08b01b6125410386b7070a020206dc0db0d161ecc006885481b719a434287b90d9e036a086c47914b503a60ec83a305c20ba438740db81161adc2f58c3d092a081c1c28497090e22a4175862b05da17ec198870f0222148c22b81aa8073318401c87308117001404540cb97b216d45e0408b81b603a404588b30cda087c34387bd05aa032c3e288ea819703a433686870f7a0b543d8874517e6208c065882a811703a406d85630cd21a1c3d88bf3110e22342ec844d112e29ec09c808a81971f0c06540db892a20ec24a86690d0e1ec45f980e90ac6036c37480fd923e00e443c40db81b603a608680e907061e143dc85f90be6243c3c2810d01d20e0c2fc87b9062203f410b410d800a043444a87850f661cfc4698c4506f2200a074c00501d20434095817190e6058e3c287b90d9e287442f412b8f0a1ecc3c5872b112a16043ad81c1112d03a6002849501d214cc09585b681d3125407485b6828b01d41f3816a827317ec144410d821a038a09bc3810c8e04a63228128821b1a3c2f5810d0ee6191435b838317ee04a415e87850f66209c39f8379065617643b0871a8253127c34981278bf625ca086c2bd111e041e39588548197009c18e8a7b1562298c1c98879186e18140e18709019503f62fd81ca81e30c4c183809281db0b9c07640d18bd20342076c481056d03460488258818f1bec453872b10e102a63418a0b0e5613da053c66714de1cac3d040a380e22b62040c0811129022e44987c31119020627388a880db01b4296401f96d6007c5be406b889a0aba032c483031900161b5800480b31b8c4bf405592f22602002c005092a001424882c280431154377400586e60e6c1bb80590ac623ec0108055000901661268004808b1e34226818c804313fc022400580420dcc002856306ee13fc1cd88fb008b18745f0400586ee00141b9804507120192022c0a301ae1dc43da8bf5007314d42fd85d280430014247837706e600e4054802106ea158c47d839b008a199435c851507da2c1c0c040479086132a022c021070e091401c80050cfa100c2648047034601640224047880619f41ba865d064e04343918170808b001401c8021048a0e1c0228505080602041bb83730d7219f41ba85cf0b9a196401a82b90f2603442a24045880619f42648375008a029c0d1855f018d00861b980390ac600141bb8375008e0e6c47d806b0fe20dcc1bb8375082a16c41a1827b04ee09c437a878701da0082035c0a906e60ddc01c856311f6011c13d839b020e0cec19f8271049608fc1a18231011600141ba866508061bfc26a85cd096615f42fd80350e0e01ac28286b904220f3c3a640ed8a7229f401682f302722e1a035c403122610d429a83d70d5a346c2d1404786ee00e40028375015201ac023826504d21e1c1c483750cfa100c02c81a30cba0c9c38c817080b30dd4332833d01e203b41fd85e2808f0dcc1bb803900d613a405483890ac623ec045800506ea01640d1812901aa03c407684cf04fe1bfc023843108561fc446e85cd0bf62ffc354822f01fa178c21b83d481fb1f243e587970606299c2b5814480d702a41c4837306ee00e42b188fb073600141ba813704ca09cc13a822500d6068c19380a7024e1fc407e853914fa00b426f82f3027304fc5af406b820e0e2433280ed0bc6031c09383fd0fe203f421a83ed02c601aa09bc37306ea0ddc05483890072158c47d839b000a01640d180f101da1bfc0948bdf0a7229f401682f317a504a61c481a3099e2b24416822f0df2173202cc3730b1e043438383fd102a2a1402c827e818f19f4201826d086a010406340fd953a189c5ce40a986e60ddc01c80050ac6028e247839e8117158c3bb84a11362220447289530e42247a035c06b028204dc5a9406b96b204e45cb404588061d7c27287a912ae120c38640398cca01141c48373000a)))) (q (q (ReplayFast.packedGroup 6 0x5f425b86be80071cdc0728003003e00840718077000a0e2c2428035011a05ec27c85df035a24740f8894b15060c6c07c860b00220a7201ac485126614f415d85db051a00d401f83e102fa0c6a01ac5db048e0c5408e838b0d2219840d2808b08920f4c18d817d018a19ec396402181c601dc2fc801f07161984010859b15a22a0c01a847101860c6c04a403580ee17e408e838b0d2211540b9864f0cba1c9c02d84388043038c00f86910cc213e4257878d0cf614f415d81bf0112128a001c679003e0014071838b0cc2000c42180350cb216542c984ef008e02240488045011a1574201837d04220082022c69115060c6c3f640358b96173c24087c08007007c1b8800501c6000c541803501ce18e201ac0e306e2007c0018a830cf219840228035048e1b1201ac60b01c5000e01a8003008b08f44d440038cf219840018593008a05f40bd801b063601c415a83050a7a140c23f82730b99011632c838b0bbe05d415d81cd0305000e1c586910cbe0ef40018071048e172468584bf056a028c0e680b0806b19e4002838b0d22198432d8035065a05f40628364806b196c33c8011047a089c26485cb009200d4383853d0aba09fc201837d00bd007e1b880e30cc217b4441801f0cf216441428045078617b4002838b0d220a3c148806f077a091c032406f865a033c29280c503fa237a032c38b001e01c419682bf0cbe1ce400181aa808b007c2c880e301020194186806e803f038c00f804500ca0206123823d027101962f6838b057e118c0388080808b038c18680450cb2174c23b806e808b05cc551844f0a79007e2f680e3071601dc226816b00ca11d432c8045028a23dc2cb801e81cb198407186af0336067c07286910e6d067e43685f10fb9066e071838b10a906562868352830f04b40364183888a14f208ec88300ee0e2c2fb8249023a1e22076c66301d9053e331814f0d2a197a0bbc1030e06114c1a285350eaa1b6a0b4c2ed02d105c6370863082d3179c31b40d18a5203443994163846e058a082c6b7020905961ce858b0786127c147812482c70014445413f8462009a099c3b1026604fc5ab413783c21402092c4770c49043618586f68093120c02440ef87f21804260403f88aa2b4a010c0770bf2008401f809508e103b634785e9049d03ae2f789dd07d20f8c00d40d58bf6035440d40c38892030a074c58907c622ba06ac58b093d032649a82f310d9030e25a8ad102e502a61eb816a813313ac1ee84b881170aec03b85db034a088c0d682470fcd02161948098808b0114042808a808b0114042c6bf02fa0212053c10b052e118204cc23d04c5022e349849f07861afc36e81d310ad01a63418a0b00d2229a029c4f9095e014a040c291027101ce347860280a7014c049400d811601cc03b838b001a00542b18683000a0c3c2ed82bb04620a3c24487850f660dfc2c180d5066e223a039c00d0922125400280a9002a158c0068491034e125434184990116020422680730c2a154c1cd87710fe901ce22685eb093e08b40928659061223240ba817d010a01cc363816a810300140068495032900e6002837e803f0fac26b8a48801b003401c801f091e1d7447e402180ee0e2c37e80810355007e01c80150ac6022c00f807707160034274859d040203a437e81ab01d6123c0fb86c90efe073c0e9853b09ca01fc0d2844b0dd60c6c22f801a803f007c002800d0072123c53a872b14ed007e01c808b04020034274801f0d3615ec29a80150ee21ed200fc59d0072022c1008005002a158c074801f04a6088c2cc80990e1d007e0458039040203a400a8563001a167424788fd09e2125c00284e90ac217ac3478189004215c4053801f035e03ac0ad814b010a1394423807f04fe1184225862f0dd5007e2b185eb0d1e06242b0820109e200842b884e908ae007c0aa8c1f022202662fd877117e9007e22e84570d9208040748497090e17ac00f80c9010a211c0c6811104fe101c0764021800e2ae454c8a3b02b6052c08689ec803f03ac0d48168801b001400a868306fe022c006803904021bf40ad801e801b0054341800506fe00542b1800d0d161ee4367800501de18ac2fd80210cfa0262010c0150ac6001409b800d01de1a2c3dc86cf0c5617ec30f85910a42030a006c005004219a434287b31152003443a4021826e23f401c808b0402158400a85630bd6062434587b30f721e2c3678163176a121c41b862b014217ec30f840d02ca0f5c010416581922f940aa81d507b62e9c0f58b8e82c7005409b88fd0cd200e404582010ac20624284841107361dc45d88bd902ce2d8c0ac8419174211e42464137891e00e2077c8750e5622a2032c065022100e60028038818f112c00d4039802a1a0c1bf803901160e2c00a86830ac619a406386b9026d031e343808b002a22e446c87bd05aa1ecc39f8633126900e601c80150ac6022c3c280a90f6601740ca873f089a058c063859108060f642648294818f022c00a8669032a1e143d9873f02c6158c226874f02fa1ca405480c7008a08c4077808482c713b4388899907e500e600a85630d1e022c34186b9007206040b18b3a8073065400a85630ee200e2077c0ef0f01007e03b829f025a062400f816382ca175a00ac005002904e654182cc825709cc2e540cd88b6159a022c5eb0089030e405870e8103) (q (ReplayFast.packedGroup 6 0xfc00d80670a42004c2088689016a23f4330802500d204b404b8b3b0a2215b42bb8a1b16862a6403c84950372062435e804680d300fc00d866109b6145c59d4025804a008c555406784fa00fc47e8a1b08ba01c200ec067053e0074030803f00361a740538b26803b00fc47e801d08322c6401f81091589019e55c82a515c901960cb80108093198402440458d3e1a6434e866513da2a6459d813b026a00440348a5a803b09f44f6401b84e601143228641014a006c078801b06f219140228a1f003600740fd806504fa006c02286450c8227b42e78acf153213641d7809d14b61744585401d8cc2045c06d401b808a191400d801d06120c5c22c80930956063c000401d803a0114023c8070c8a190405a826105b20c6200ec01b008a191432082730956173c50f84090a7a063c2cd401b808e0484047808d068e0114322864904d619fc13e82db03a20d5c5368635063e1c0430c808505ca034c00d801d00ea019c52d8a99013a04d405f8a7880cf26e44e389c101e626f2023c0450c8a19040338091008d029620485ce80cf011413586450c8210f2032c69911860462022c067008a198c34f86990cc21a7433283af076a2c2c54c830b06da0574139827d06f2019456789ed0fd20d3409d8a5b0022030409180ea80cf000425d869f0d321a740ae8273159e0854033812d06de14240c78b3b0732001c5858011021e052c52d406784fa27b413b8273008a016432286610d3a191c3f4803900ce141459d874903de050460c840115322d240948c1a80cf198401c827d04e6057402280590c8a1a743238067011e155460c86eb1692063427f40678cc21fa44f688fd009600e41a38023159e12ec32086490d3e1a6434e8d6116160da4418811f0e3e348c0338011000e04ec59d86c11531019e33280f7147206240338a1a808b0164022898f0f0a1ee43678512808b191402c816b0d3a2b1c0ce8125071e2d241398acf05a616d459386eb079a02d466b80a5084e303c0eb81b1167627b454c860d0089049602c86450d3a05ac5638125022105ae02c81638c3a206c5a4415d84ee2ae20a6c28f158e11020a4c39302ed044e0188113035d04e63e18138828b070c40c4139923e21e42378393063a0b5416786d307520eac4c68c37014206e4373413184820452094cac709fd046e2b68000821b134451640fd81fa0a941538ad481fb2a841518aa481f31a6434f83b7095503ae51f80f681d3056421384d901d2005c1ad86610a2d03a621384d90815039e0ac812281cb18f41d940e38b5602bc12f40d58bd6111c23b811081a3141400040cf8c7e0b2c2bd407d80f2066403e40c9800a227a062c03f03ed01ce1c58072818701643f787cd0f0a1fc205bc76901d100ce20e803281631a3c0d040a9882a04c2051c5e70451026620a847a812b1e143dc86cf0f3d022e5fa80898bf61142043c6870f661ee417f86cf01030aa41408a2280e327b4037cb2708322c62032c065109d01ae03585d880d3053405b406582c6239202cc495000101563598000800717fc0014053971a1cd45c8404f86da0032026c0190026094a024c51507da2cea023c08905ba0132022c41d013a21fc019403f891e0002019c025009d005606080330292005201ac15d0225008618e86ed1889007e153806c802b001407c4011947a28ec35140038b020262000c021121e000c4848001068e0054008856301c624441f187370be2155c1c4888f121a23ac07589dd07d22a0c00f8535086e274452389651215000e00080e30006004439b8021121e17c41a380150ac624442ab8389111e23ac4cc873d0e7e2fcc3a988790ece1594483402180b6000c00a88eb05e6000418e80210bea00fc19982310f5a00d4485403f8002005400888eb121a1e9c39e40218002000c00a88eb0a3e2422008c73701c6004401f8003053e24240758020807f1cdc0008015000623ac07e80050f9219ac4474001916600044878045008e000c14f800500420dc401f4047802a23ac00182f3121a28a41b88910808b0154022837113a9011600a8003053e032400288d90e4a1cac2fd86010e7627cc02c4021804220fa000c371000a000401fc03f1211000600080e2807f2444001872b111d00d633a83930c0227c200ac36d0029008622680d0802b008400a8909116600d41b98021111e1bcc013403581c61cdc01f80210d220e441b68034807f01141b6803e808b0084022873701aa19b434387b90d9e18ac487404586da22ca01fc021006b0054484402186f62442001c0350042000c01f8015122100fe00180e310aa0434484403586da000a010c37b0007000c48880470006215401a80e300ee00340028021007e17843708045114100fe29784fb007e0dbc3fd403f81c6178437089c5007d008601a800d01c601dc024802104621b844e28045007f021c01f84ec808b1a2c5fc8044804300d4006804901c60e2c30585db05da0b5c0108943012a20dc40687e300a60be2010c0e30bb60bb4010890e80a71a0408d80528093038c49a88d900aa1b842ee8020808f000c493800310aa00d407180470092016e002888e8093178437040478e6e1a4401a85f901c60e2c48786b90f0606046028129124901162d280a902e100fe257811b00d100d6071811d1211008641b856902d9007e18a8a8d0035000e00188548023) (ReplayFast.packedGroup 6 0x217404a885b0cd200a404486a680530164006878510be1ee43678a1d10ba025442d808b00b21e1442f87b90d9e1a943154027843232aa012c5370e05001e00380728047001c058401f800e060200ec007140d006e00387ea80330054118800511fa006427e8a77004e1f9200cc015046200644aa88b28033004c00a80050032006c347800101da01ac082401b80b2001444b88950bfe27d444b40198d0600e200bc249002b005c00980150002001c2b185f5049e081c32a864b0ca6195c066814e802f20fc0094015802620fc00a84e90002031406e80d6802b001402c8013022a00543c287b90d9e206c31540158ac6225c42288d500c60de44024013801a2422008c0a10441003e11885a68017094447e40078c8e1a7434c869f0c82002c00984e9002210a400380110016003c21489c900ba005a003c4bb09c6001c00a40178026198427a827503cd004600984e9001e002c33186410cc2191c0088037007601fc0aa89c909c609d406281e71261004600581d511fa004c00786450c821a7c34c869d1632004420b8007164e12ec00d84108027003c00986990d3a18dc00b8019001e002c34f86990cc21a743328b3b02ae00c428b84d913922d242458023002206bc077401996760064007800b00261a6434e8637015e15b42d44019801e002c322866100322cec219802f0a2e09d453680e28033003c009869d0d3218dc005812d02ce05840ad8019167e2bd452a8b37152615ec05c82c908de076c1a784c703c5006e13a85ca8033002c0b38018801f003c3308910801f006c0078017801610cc59d400f8bf6006c630838d0016005c13d81610156017c018800f04ea0074041801314362bec55c8acf0b0e296a00ec00b00261904324834700ae0da200dc1270016005c0b085fb0d3e1a6434e87850f721b3c000801d03aa23f400d8010803b13a400586410cc2191c24d842909ba18ac01640178bf625cc00b401b89e2001a00ac015002100660ad8a36802f000400580130d3e1a6434e86650af602bc2198167006a09ec018811300760afc24a8461071e005c0f48010801701640054017802603f450489ff05422812005c001091e006c00589ed15722cec00b8040801727b447e800b0036004c00e835d04fe086c00c81090b5601ba00ec01f004a27b4011801b00262bec55c8a9913922d2400e82c908de0fbc52d401f801627b401184e90036004c1ae847711fa004c57d8ab904fe00a4037845d008a007c50d40298b8a1c7400c840c804b046c5a140238cc2008a005c00b13d9008e2bb803302a61462005c00b004a16c400986450c8200a40118415084e10b42e78b2713922c6457d82e70776027c2dd86d70dbe32b436583f508d62d0c18080471531008e014800b004a006c009866104fe09ac01185771849008e0098afb1616008c34f86990d3a2a6407c81b7074e04b40af8065015900ce33080b3036615dc251851108e620a2017c6610a32145c2b688288053006c55c401d8cc20564121400b80362ae44f6802f164e008c012802f00162cec20a85b100261914320803315f62c2c2e789c9013e0b1c00e82e700a200a405986d7168632b41fb83c1166100ce0178435001500a60e2803c801700bc00d88fd00662cec47e801b002601044e989d713be0b1c20b89db08aa11744f189b908ca00a404d82a7001606dc0e289c7036627a2020c8fd00261a7c330869d083a106c5888aef08ba0afc50782a700da04b404c403393962abc20d8ab4805f009400d801313da2bec5858b3b002e10542128403091e01241bc827f005e09a41458a99060200ca00bc4730d3e1a6434e88fd012e35cc00b84bb0082001c00840258036004c012800113da2bec55c8b0b1686027c1638023038a123c47e8043167600f404b8c15164d010e247801315f627b400d8ab9058e15dc54c804308221bac26c8b3114b6119c1f74043953227b400d8ab900462c9c00e8042807b106c2358cc68067004c4f68afb15722c2c5a18b49013e008c16381c508de331a012c0250ae60002012c01315f627b400d8ab9013e2c2c01e8b19004a2a6402180330dbe1b2c023827e8067014401984150e0a2cea023c01315f62c2c419807b15ca0a7c16f4043836e004c57d82c7013e2c9c0378051198e1b7c23684650d962d2459888330c422b92017c3a711d5009601289db005e272a01ecc150036004c4f68afb15722c2c593809f004600740d9841500a2117436c876b143500764f6802300262bec1638a99036e00742328455166100764f6801315f6027c66388850836011200dc01b04e219043228043002e173c22a81630c8a1a7401e8110803700fc47e807111fa27b404b8b3b0c8a190434e827100362d242e586eb0222206a00dc6430cc203a452d801b0a3215dc54c81350fd1006e0098afb159e027c096836f06f2204c1cd8b0a802f198c212807e802709f44f6803f00361914320801d082204ac01f801d00361a7408580a70376148400b8647008e0694156817f05660094009866501f60ee420885b10d3e1a642e28acf002229e405d8ae4808f007401f801b0d3a029c29080610cc619940268046803b007401f88fd003619840378b270836117459d8a1b030e145a00ec03f11fa006c33186450c82199414f801d009a09e44e7826f0f36103c038401d853e007413e89ed008f))) (q (q (ReplayFast.packedGroup 6 0x2fcc558802110f2247c1c9810108de0b4c1d480110755001e003802d0c0201644604007800a002400386010072124400480070c0200e430488950bce01541a385b10bf6012c31b800f04e61e443528013019500260048007000a00cc3ef8019072618042d88059115a00040818017002a00a41b385350a821d541d581dd009a002c0068ba28033001c0028601092222a2003c03d0032001c2bf831d0c1a1804307866f07260144558805f00a61d4c3d584c50012015a00cca43000d003e23986eb081a0f44088400980620002003c0090c02016400340098b62003c00c831d0e7a30fc3a28009186d006602c898d046220fc40d40098cde183c30680090b66095c00c8ab107261d543e583ab075221e417881b9063a159400f8c450e7a0824262851b0441007e0978197097900661c9831d0e8e1b4c1a2873f0f561f3c3aa898d188a02f443c83ab075208d40dc82f105de32ac14384a7095215942a5400f87260c7430486010bf6003c61b83450eaa24ac49483a900aa05a2007c0330fd2002412a834700260e4c14f831d0c1218042fd892b1252003c02a85e70b3e0092007c5b1125624a448a80450146032a004c6090c0217ec00c800f0076002401a400f80b200dc441800e80331804304805d00b600fc1c9831d0c1a183c3378051186e2ac42d982570b6a03fc02f85350386014c3a987550e7e1eac1a48335131a129405e802b0476138438b84e901a2327417a874b157e00641df801e80a70eac02983a880bb0c74304860d0c02183c337805900b9017e0c880530e5d01761c9803300be0184441805d0fb50186019839300ba203a02fc0330726204402ec0510e05016e02c89a110f6220c4cf40578c02016448c4053836a0f7a028c6d3068a1f3c3aa86ab075616341d4404f863a1f243e587cf0e7e0d1416a833504ce2ac2026c0410af500260c28008809705bc004402380461dc2024c47d0011011e52e8008808b142c00440438a1e0022020c6b1001100fe33d8008807b008c475403b8046254201cc023113500de0118958806b008c432400f8046219a003c02311f1000e01180090d6223ac46a8003109618b446d4003801e001c4698003001d00ce1be8008801f003c410403186b20022017c0230b7e23aa005c00906e20df4073818b0015004e011839a801f0004004837d00460024002802d11d6003c52e849b002600bc44487df026e229a017c023005a23ac01787e8801f1254007402f93d622ca007c023000a003c33888eb005a004c01788890fbe0e4c08181e1002e00a43b3843b0a8e15243aa875106060d145f9814706aa0d4448f801906460b4c1a5402f8fd2008c01680050026003c47581e113d6037c00280f7097600bc46880150c02014a017c009000a03dc3588679188615dc5c24013804623ac01788a8801f00240008531001e0dc401188eb1196004c4f580c8802700241be87f8801f002401185070cf61ac4007801302a100be40289eb11a900b61b8800880170434005402981ca114a011c37b0011007e20f88fc803b108447e401b884623f200cc04b11f9005e27988fc802b0fc447e40138a9a2412007c4af12090036239856e80130024488400b83262412004c0090036005c1b6801b001204741f288fd001a13f43c287bd05aa1eec36887b905621ecc39f8017068e01641ce805b11d6002c482800f066a18ec190890f104e242c17b81e107fe23fc3df8143072a150c0a2400f801a002400d811d001e016a005c00900360474006805b0016003e06f88268017002400d811d00b20e740b2881b0c3a001400580f717210036004801b023a01641ce800b0d061c6c0b2881b0185002e004800b06de005a005c36f00250026000800911d60db4005800911d600341bc87690031002e3c287b90d9e1ecc39f849500b6002c00a8231131a23543cf88d0801700241b688ea8013003424a800b0f0a1ecc3dc87b10f2e1b3c5f980090cb2162440d8775003e003c4c78993032a2412004c3a50ac6003401180b713e609ac1ab8009003a04c2011c81b121e007e3e68784801f1e5c28e890f144621c42fe8872801712540058029189e1ee436787b305fe243c006808110a9002e0068495003e002c33484fd0046003a014c231001a04543c287b90d9e242c42a8677121d008e1b787e8801f003446a8015001e212a00fc05b068e04fc00a400d802600040068859003e1254495401f8f0a1ee4367800d06da236c479401b801a2422007c231010d003600687850f721b3c0008a1d092a243a006c90d00b61f64006836f0052013c0078001092e00fc0068683010a007c017828f14b2006c016803080371a3c2fc81990242154415f801b0a76307c03a802280631a0c014800d007e003c02d804f003e0cbc07b88fd0f0a1ee4155829f09b6145c01885e507ae00ec2118b7d171e09fc1b1813300d900c601f88fd001a00c422e827f04d602a2017c8fd0fee0ad403a803100fa117407a402d889a035a00fc2ed0f0a1ef416a88eb075a1fa40f08826801f0164027890f0052003404287850f721b3c3d9878b0c5200a4347801f0d061ae40078077071617e42d085a50afa0f5c0a685a708c203540de8a59048e031c0bc81aa8053013c002802d005201643c2872b0f721a5c44b402d800a041c446402980b200343c287b117e61ee4367885f143a) (ReplayFast.packedGroup 3 0x1df40248986802320e44b6804910d5003e33888ca801b00f44688715122d001e00080230016002401e80410062011c021849d000e0c7402787c30292245a003c041007a04b446880070876033c0ee812f027a01345ce852b1751002e005802d005d002e000848f001a004408180010062003c0968347005215040058013174100460008031113d003e00b889e801b00b44444009800a0024447400b8082002c0674009801200b44594009807a311439e8745000200c438a80010ac2311439f87530e7a1d145f9896f156200843398879123e0e4c17b8743001204042a1851b05a608741a54009988a1cfc3a9873d0e8a)) (q (ReplayFast.packedGroup 2 0x794459831d009e289448f86731562313420981390c0e11bc1a2876d0eaa0ea4179801d0036004426183bb004e0832001c009001600f4011800100620eac21d87550eae1d441a286cf17e6003400788db007a037c00880130e2a000a007c03d0de228940074013825a00f406f801100261c544254013873a) (ReplayFast.packedGroup 1 0xb200cc3f48005005a243c011800b001200f406c80e101be001c0008031000604bc09d81df027a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27094 : (runProg 6 (evenMask 217) (s27094,get4 s27094 0) p27094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4381 u29 29) u42 42) u93 93) u106 106)
  have u67 := (R (R (R (R Z4382 u29 29) u42 42) u93 93) u106 106)
  have u5 := (R (R (R (R Z4383 u29 29) u42 42) u93 93) u106 106)
  have u69 := (R (R (R (R Z4384 u29 29) u42 42) u93 93) u106 106)
  have good : Claims4 f s27094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4863 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,Z6048,Z797,Z797⟩,Z1797,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z315 7),Z5301,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z6300,Z1023,Z1023⟩,(R u71 Z2022 71),(R u121 Z3060 121)⟩,⟨⟨Z499,(R (R Z5529 u29 29) u93 93),Z499,Z499⟩,⟨(R Z1207 u20 20),Z6572,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2264 u42 42),Z3434⟩,⟨⟨(R Z647 u69 69),(R (R Z5771 u42 42) u106 106),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 Z1539 126),Z7049,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z2512 57),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4956 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z6104,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1843 u40 40) u52 52),Z2874⟩,⟨⟨(R u7 Z342 7),(R (R Z5374 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z6354,Z1077,Z1077⟩,(R u104 Z2076 104),(R u126 Z3208 126)⟩,⟨⟨Z538,(R (R Z5563 u29 29) u93 93),Z538,Z538⟩,⟨(R u57 Z1245 57),Z6640,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u46 Z2304 46),Z3501⟩,⟨⟨Z681,Z5811,Z681,Z681⟩,⟨(R Z1604 u127 127),(R (R Z7263 u52 52) u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5016 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),Z6172,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z1895 u5 5) u38 38),(R u121 Z2949 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5428 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z6408,Z1129,Z1129⟩,Z2198,Z3320⟩,⟨⟨Z564,(R (R Z5612 u42 42) u106 106),Z564,Z564⟩,⟨(R u92 Z1326 92),Z6700,(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R u63 Z2413 63),Z3566⟩,⟨⟨(R u7 Z722 7),Z5962,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R (R Z7603 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,Z3868⟩⟩,⟨⟨⟨Z247,(R (R Z5237 u42 42) u106 106),Z247,Z247⟩,⟨(R Z943 u3 3),Z6234,(R Z943 u3 3),(R Z943 u3 3)⟩,(R (R u102 Z1975 102) u110 110),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z454,Z5483,Z454,Z454⟩,⟨(R u71 Z1169 71),Z6480,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2238,Z3372⟩,⟨⟨(R u92 Z589 92),(R (R Z5666 u42 42) u106 106),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1374 92),Z6852,(R u92 Z1374 92),(R u92 Z1374 92)⟩,Z2454,Z3642⟩,⟨⟨Z770,Z6004,Z770,Z770⟩,⟨(R u102 Z1739 102),(R (R Z7796 u52 52) u116 116),(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2767,(R (R Z4789 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z803,Z6058,Z803,Z803⟩,Z1808,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z321 71),(R (R Z5317 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1047 u5 5) u29 29),Z6320,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,(R u104 (R u102 Z2059 102) 104),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z515 u3 3),(R (R (R (R Z5545 u29 29) u42 42) u93 93) u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u84 Z1215 84),Z6592,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2275,Z3445⟩,⟨⟨Z652,(R (R Z5776 u42 42) u106 106),Z652,Z652⟩,⟨(R u126 Z1545 126),Z7141,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2535 121),Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4971 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z6120,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 Z1851 104),Z2878⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5379 u42 42) u106 106),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6368,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u57 Z2100 57),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z544 u67 67),(R (R Z5573 u29 29) u93 93),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u121 Z1276 121),(R (R Z6648 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2344 u110 110),Z3519⟩,⟨⟨(R Z701 u110 110),Z5828,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7289,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2607 u116 116),Z3833⟩⟩,⟨⟨⟨Z152,(R (R Z5198 u42 42) u106 106),Z152,Z152⟩,⟨(R u84 Z903 84),Z6188,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u102 Z1902 102),(R u121 Z2953 121)⟩,⟨⟨(R u65 Z424 65),Z5447,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z6428,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2212,Z3325⟩,⟨⟨Z574,Z5627,Z574,Z574⟩,⟨Z1353,(R (R Z6710 u52 52) u116 116),Z1353,Z1353⟩,(R u63 Z2420 63),Z3575⟩,⟨⟨(R u71 Z736 71),Z5972,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z7639,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2660 u116 116),Z3882⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5248 u42 42) u106 106),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u84 Z950 84),Z6248,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1993 7),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z464 u42 42),(R (R Z5509 u29 29) u93 93),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u71 Z1175 71),Z6492,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2242,Z3378⟩,⟨⟨Z594,(R (R Z5755 u42 42) u106 106),Z594,Z594⟩,⟨Z1393,Z6878,Z1393,Z1393⟩,(R u46 Z2467 46),Z3654⟩,⟨⟨Z779,Z6018,Z779,Z779⟩,⟨(R u102 Z1757 102),(R (R Z7830 u52 52) u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u126 Z2803 126),(R (R (R (R Z4816 u29 29) u42 42) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4898,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,Z6076,Z809,Z809⟩,(R Z1816 u67 67),Z2848⟩,⟨⟨(R u71 Z332 71),(R (R Z5332 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,Z6328,Z1056,Z1056⟩,(R u104 (R u102 Z2068 102) 104),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z519 u3 3),(R (R (R (R Z5549 u29 29) u42 42) u93 93) u106 106),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1223,Z6602,Z1223,Z1223⟩,(R Z2289 u106 106),Z3470⟩,⟨⟨Z657,(R (R Z5781 u42 42) u106 106),Z657,Z657⟩,⟨Z1559,(R (R Z7172 u52 52) u116 116),Z1559,Z1559⟩,(R u121 Z2544 121),Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4983,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z6142,Z864,Z864⟩,Z1859,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z5419 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z6376,Z1108,Z1108⟩,(R u121 Z2123 121),(R u126 Z3302 126)⟩,⟨⟨Z548,(R (R Z5579 u29 29) u93 93),Z548,Z548⟩,⟨Z1296,(R (R Z6666 u52 52) u116 116),Z1296,Z1296⟩,(R u62 (R u46 Z2358 46) 62),Z3528⟩,⟨⟨Z705,Z5860,Z705,Z705⟩,⟨(R u92 Z1638 92),(R (R Z7459 u52 52) u116 116),(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2613,Z3858⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5222 u29 29) u93 93),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z910,Z6208,Z910,Z910⟩,Z1914,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5468 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R (R Z6444 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2219,Z3337⟩,⟨⟨(R u92 Z578 92),Z5640,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1362 u28 28),Z6744,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2434,Z3614⟩,⟨⟨(R u71 Z745 71),Z5984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z7701,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2664 u116 116),(R (R Z4741 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,(R (R Z5272 u42 42) u106 106),Z290,Z290⟩,⟨(R u92 (R u84 Z998 84) 92),Z6268,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u104 (R u71 Z2007 71) 104),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z483,(R (R Z5514 u29 29) u93 93),Z483,Z483⟩,⟨Z1196,Z6508,Z1196,Z1196⟩,Z2250,Z3386⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z5759 u42 42) u106 106),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6942,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u104 Z2488 104),Z3703⟩,⟨⟨Z785,Z6028,Z785,Z785⟩,Z1773,(R u126 (R u102 Z2812 102) 126),(R (R Z4824 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4934,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),Z6092,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1822,Z2863⟩,⟨⟨(R u7 Z336 7),(R (R Z5342 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R Z6342 u52 52) u116 116),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,(R u104 (R u102 Z2072 102) 104),(R u126 Z3200 126)⟩,⟨⟨Z526,(R (R Z5556 u29 29) u93 93),Z526,Z526⟩,⟨Z1232,(R (R Z6622 u52 52) u116 116),Z1232,Z1232⟩,(R Z2294 u106 106),Z3489⟩,⟨⟨(R u46 Z667 46),Z5792,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1600 u93 93),Z7198,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2551 121),Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5012 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z6160,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1885,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5424 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1125,(R (R Z6394 u52 52) u116 116),Z1125,Z1125⟩,(R Z2131 u106 106),(R Z3315 u127 127)⟩,⟨⟨Z555,(R (R Z5608 u42 42) u106 106),Z555,Z555⟩,⟨(R u92 Z1315 92),Z6692,(R u92 Z1315 92),(R u92 Z1315 92)⟩,(R u63 Z2404 63),Z3548⟩,⟨⟨(R u7 Z714 7),Z5954,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z7518,Z1659,Z1659⟩,(R Z2635 u52 52),Z3862⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5229 u29 29) u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z938 u3 3) u20 20),Z6224,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u102 Z1957 102),(R u121 Z2961 121)⟩,⟨⟨Z443,Z5473,Z443,Z443⟩,⟨(R u71 Z1161 71),Z6460,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2224,Z3352⟩,⟨⟨(R u92 Z582 92),Z5647,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R Z1366 u28 28),Z6784,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2450 u127 127),Z3619⟩,⟨⟨(R u71 Z751 71),Z5996,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1715,(R (R Z7780 u52 52) u116 116),Z1715,Z1715⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4774 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5277,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1008 84),(R (R Z6286 u52 52) u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2016 71),(R u121 Z3046 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z5518 u29 29) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1203 u20 20),Z6524,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2260,Z3424⟩,⟨⟨Z626,(R (R Z5765 u42 42) u106 106),Z626,Z626⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z7007 u52 52) u116 116),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u104 Z2500 104),Z3726⟩,⟨⟨Z791,Z6040,Z791,Z791⟩,(R Z1790 u3 3),(R u126 (R u102 Z2818 102) 126),(R (R Z4859 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4864 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z6052,Z798,Z798⟩,Z1799,Z2831⟩,⟨⟨(R u7 Z316 7),Z5303,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,Z6304,Z1027,Z1027⟩,(R u71 Z2023 71),Z3071⟩,⟨⟨Z503,(R (R (R (R Z5542 u29 29) u42 42) u93 93) u106 106),Z503,Z503⟩,⟨(R Z1208 u20 20),Z6576,(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R Z2266 u42 42),Z3437⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z5772 u42 42) u106 106),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u126 Z1541 126),Z7078,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2518 57),Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4966 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z6108,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1844 u40 40) u52 52),(R Z2875 u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z5375 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1079,Z6356,Z1079,Z1079⟩,(R u104 Z2081 104),(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R Z540 u67 67),(R (R Z5566 u29 29) u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u57 Z1250 57),Z6642,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2310,Z3503⟩,⟨⟨Z683,Z5812,Z683,Z683⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z7276 u52 52) u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2585 u54 54) u58 58),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5017 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z6176,Z897,Z897⟩,(R Z1897 u5 5),(R u121 Z2950 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5429 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z6416,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2200,Z3321⟩,⟨⟨(R Z569 u28 28),(R (R Z5614 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1328 92),(R (R Z6702 u52 52) u116 116),(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R u63 Z2415 63),Z3570⟩,⟨⟨(R u7 Z723 7),Z5964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z7627,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2657,Z3875⟩⟩,⟨⟨⟨Z259,Z5239,Z259,Z259⟩,⟨(R u84 Z945 84),Z6236,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1977,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z457,Z5484,Z457,Z457⟩,⟨(R u71 Z1171 71),Z6484,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2239,Z3373⟩,⟨⟨Z590,(R (R Z5670 u42 42) u106 106),Z590,Z590⟩,⟨(R u92 Z1375 92),(R (R Z6854 u52 52) u116 116),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u46 Z2455 46),Z3644⟩,⟨⟨Z774,Z6006,Z774,Z774⟩,⟨(R u102 Z1744 102),(R (R Z7801 u52 52) u116 116),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2769,(R (R Z4799 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4869,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z805,Z6060,Z805,Z805⟩,(R Z1813 u67 67),(R u63 Z2839 63)⟩,⟨⟨(R u71 Z322 71),Z5325,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1049 u5 5) u29 29),Z6322,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,(R u104 Z2061 104),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z516,(R (R (R (R Z5546 u29 29) u42 42) u93 93) u106 106),Z516,Z516⟩,⟨(R u84 Z1219 84),(R (R Z6594 u52 52) u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2276,Z3446⟩,⟨⟨Z653,(R (R Z5777 u42 42) u106 106),Z653,Z653⟩,⟨(R u126 Z1546 126),(R (R Z7143 u52 52) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2538 121),Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4976 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z6124,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1853,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5380 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,Z6370,Z1103,Z1103⟩,(R u57 Z2102 57),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z545 u67 67),(R (R Z5574 u29 29) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1277 121),Z6652,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2345 u110 110),Z3521⟩,⟨⟨(R Z702 u110 110),Z5829,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7367,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2608 u116 116),Z3835⟩⟩,⟨⟨⟨Z159,(R (R Z5212 u42 42) u106 106),Z159,Z159⟩,⟨(R u84 Z904 84),Z6192,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u102 Z1903 102),(R u121 Z2954 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5464 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z6436,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2213,Z3326⟩,⟨⟨(R u92 Z575 92),Z5628,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1355,(R (R Z6712 u52 52) u116 116),Z1355,Z1355⟩,Z2423,Z3579⟩,⟨⟨(R u71 Z739 71),Z5974,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z7656,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2661 u116 116),Z3883⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z5268 u42 42) u106 106),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u84 Z952 84),Z6252,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1995 7),(R u57 Z3020 57)⟩,⟨⟨Z467,(R (R (R (R Z5511 u29 29) u42 42) u93 93) u106 106),Z467,Z467⟩,⟨Z1177,Z6500,Z1177,Z1177⟩,Z2247,Z3382⟩,⟨⟨Z599,(R (R Z5756 u42 42) u106 106),Z599,Z599⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z6879 u52 52) u116 116),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R (R Z2479 u40 40) u64 64),Z3656⟩,⟨⟨Z780,Z6020,Z780,Z780⟩,⟨(R Z1762 u106 106),(R (R Z7849 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z4818 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4923 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z6078,Z811,Z811⟩,(R Z1817 u67 67),Z2852⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5335 u29 29) u93 93),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1062,Z6334,Z1062,Z1062⟩,(R u104 (R u102 Z2069 102) 104),(R u126 Z3195 126)⟩,⟨⟨Z520,(R (R Z5551 u29 29) u93 93),Z520,Z520⟩,⟨(R u84 Z1225 84),Z6604,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2290 u106 106),Z3471⟩,⟨⟨(R u46 Z661 46),(R (R Z5783 u42 42) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u63 Z1560 63),Z7179,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z2547 121),Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4987,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,Z6144,Z873,Z873⟩,(R u104 Z1862 104),(R u104 Z2912 104)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R (R Z5421 u29 29) u42 42) u93 93) u106 106),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1114,Z6380,Z1114,Z1114⟩,(R u121 Z2125 121),(R u126 Z3304 126)⟩,⟨⟨Z550,(R (R Z5581 u29 29) u93 93),Z550,Z550⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6668 u52 52) u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2364 46) 62),Z3545⟩,⟨⟨(R u7 Z707 7),Z5864,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z7483,Z1640,Z1640⟩,Z2626,Z3859⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5223 u29 29) u93 93),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z915,Z6212,Z915,Z915⟩,(R Z1923 u69 69),(R u121 Z2958 121)⟩,⟨⟨Z436,(R (R Z5469 u42 42) u106 106),Z436,Z436⟩,⟨(R u7 Z1148 7),Z6448,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2220,Z3339⟩,⟨⟨Z579,Z5641,Z579,Z579⟩,⟨(R Z1363 u28 28),Z6755,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2438,Z3615⟩,⟨⟨(R u71 Z746 71),Z5986,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z7703 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2665,Z4745⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5273 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6272,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R u104 (R u71 Z2010 71) 104),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z487,(R (R Z5515 u29 29) u93 93),Z487,Z487⟩,⟨Z1197,Z6512,Z1197,Z1197⟩,Z2251,Z3388⟩,⟨⟨(R Z621 u5 5),(R (R Z5761 u42 42) u106 106),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6955,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R u104 Z2489 104),Z3719⟩,⟨⟨Z787,Z6032,Z787,Z787⟩,(R Z1787 u3 3),(R u126 Z2813 126),(R (R Z4828 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4938 u29 29) u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u1 Z823 1),(R (R Z6094 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1827,Z2864⟩,⟨⟨(R u7 Z337 7),Z5349,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1074 u69 69) u93 93),(R (R Z6344 u52 52) u116 116),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,(R u104 Z2073 104),(R u126 Z3203 126)⟩,⟨⟨Z529,(R (R Z5559 u29 29) u93 93),Z529,Z529⟩,⟨Z1235,Z6628,Z1235,Z1235⟩,(R u46 Z2296 46),Z3491⟩,⟨⟨(R u46 Z670 46),Z5794,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1601 u93 93) u127 127),Z7211,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2556,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5013 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R (R Z6162 u52 52) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1888,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z5425 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1126,(R (R Z6396 u52 52) u116 116),Z1126,Z1126⟩,Z2189,Z3317⟩,⟨⟨Z557,(R (R Z5609 u42 42) u106 106),Z557,Z557⟩,⟨(R u92 Z1316 92),(R (R Z6694 u52 52) u116 116),(R u92 Z1316 92),(R u92 Z1316 92)⟩,(R u63 Z2407 63),Z3550⟩,⟨⟨(R u7 Z716 7),Z5956,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z7535,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2651,Z3863⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5230 u29 29) u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z6226 u52 52) u116 116),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u104 (R u102 Z1962 102) 104),(R u121 Z2962 121)⟩,⟨⟨Z446,Z5474,Z446,Z446⟩,⟨(R u71 Z1163 71),Z6464,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2233,Z3353⟩,⟨⟨(R u92 Z586 92),(R (R Z5663 u42 42) u106 106),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1370 92),Z6789,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R Z2451 u127 127),Z3620⟩,⟨⟨Z754,Z5998,Z754,Z754⟩,⟨Z1728,(R (R Z7785 u52 52) u116 116),Z1728,Z1728⟩,(R (R Z2741 u54 54) u61 61),Z4781⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5282,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z6288 u52 52) u116 116),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u71 Z2018 71),(R u121 Z3047 121)⟩,⟨⟨(R Z491 u106 106),(R (R Z5519 u29 29) u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1204 u20 20),(R (R Z6526 u52 52) u116 116),(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2261,Z3425⟩,⟨⟨Z629,(R (R Z5766 u42 42) u106 106),Z629,Z629⟩,⟨(R u92 (R u84 Z1438 84) 92),Z7031,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R Z2503 u110 110),Z3727⟩,⟨⟨Z794,Z6042,Z794,Z794⟩,(R Z1791 u3 3),Z2825,(R (R Z4860 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4865 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z6054,Z799,Z799⟩,Z1802,(R u63 Z2833 63)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5307,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1044 u5 5) u29 29),Z6308,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R u104 (R u102 Z2057 102) 104),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z509,(R (R (R (R Z5543 u29 29) u42 42) u93 93) u106 106),Z509,Z509⟩,⟨(R u84 Z1209 84),Z6580,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2273,Z3441⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5774 u42 42) u106 106),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u126 Z1542 126),(R (R Z7080 u52 52) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2521 57),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4967 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z6112,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 Z1845 104),(R Z2876 u127 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z5376 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,Z6358,Z1082,Z1082⟩,Z2083,(R u63 Z3231 63)⟩,⟨⟨(R Z541 u67 67),(R (R Z5568 u29 29) u93 93),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u121 Z1270 121),Z6644,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2334,Z3505⟩,⟨⟨Z689,Z5819,Z689,Z689⟩,⟨Z1606,Z7287,Z1606,Z1606⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3830⟩⟩,⟨⟨⟨Z87,(R (R Z5018 u42 42) u106 106),Z87,Z87⟩,⟨(R u84 Z901 84),Z6180,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u102 Z1899 102),(R u121 Z2951 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5444 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),Z6420,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2202,Z3322⟩,⟨⟨(R Z570 u28 28),(R (R Z5615 u42 42) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1339,(R (R Z6704 u52 52) u116 116),Z1339,Z1339⟩,(R u63 Z2417 63),Z3572⟩,⟨⟨(R u7 Z725 7),Z5968,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R (R Z7628 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2658,Z3880⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5241,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z947 84),Z6240,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1990 7),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z461,Z5497,Z461,Z461⟩,⟨(R u71 Z1172 71),(R (R Z6486 u52 52) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2240,Z3375⟩,⟨⟨(R u92 Z591 92),(R (R Z5753 u42 42) u106 106),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 Z1377 92),(R (R Z6861 u52 52) u116 116),(R u92 Z1377 92),(R u92 Z1377 92)⟩,(R u46 Z2458 46),Z3645⟩,⟨⟨Z775,Z6008,Z775,Z775⟩,⟨(R u102 Z1750 102),(R (R Z7813 u52 52) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2770,(R (R Z4803 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4876,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z806,Z6068,Z806,Z806⟩,(R Z1814 u67 67),(R u63 Z2842 63)⟩,⟨⟨(R u71 Z330 71),(R (R Z5327 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1050,Z6324,Z1050,Z1050⟩,(R u104 Z2062 104),(R Z3118 u116 116)⟩,⟨⟨(R Z517 u3 3),(R (R (R (R Z5547 u29 29) u42 42) u93 93) u106 106),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u84 Z1220 84),(R (R Z6596 u52 52) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2277,Z3447⟩,⟨⟨Z654,(R (R Z5779 u42 42) u106 106),Z654,Z654⟩,⟨Z1553,(R (R Z7156 u52 52) u116 116),Z1553,Z1553⟩,(R u121 Z2541 121),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4979,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z6128,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 Z1855 104),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z366 71),Z5387,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,Z6372,Z1105,Z1105⟩,(R Z2105 u42 42),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z546,(R (R Z5577 u29 29) u93 93),Z546,Z546⟩,⟨(R Z1282 u93 93),Z6660,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R Z2346 u110 110),Z3522⟩,⟨⟨(R Z703 u110 110),Z5832,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7392,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2611,Z3841⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5214,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z905 84),Z6200,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u102 Z1905 102),(R u121 Z2955 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5466 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z6440,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2216,Z3333⟩,⟨⟨Z576,Z5629,Z576,Z576⟩,⟨Z1358,Z6727,Z1358,Z1358⟩,Z2428,Z3608⟩,⟨⟨(R u71 Z740 71),Z5976,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z7658 u52 52) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2662 u116 116),Z3885⟩⟩,⟨⟨⟨Z287,(R (R Z5269 u42 42) u106 106),Z287,Z287⟩,⟨(R Z969 u67 67),Z6260,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1996 7),(R u57 Z3022 57)⟩,⟨⟨Z472,(R (R Z5512 u29 29) u93 93),Z472,Z472⟩,⟨Z1182,Z6504,Z1182,Z1182⟩,Z2248,Z3384⟩,⟨⟨Z603,(R (R Z5757 u42 42) u106 106),Z603,Z603⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z6899 u52 52) u116 116),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u104 Z2485 104),Z3660⟩,⟨⟨Z782,(R (R Z6022 u52 52) u116 116),Z782,Z782⟩,⟨Z1765,(R (R Z7851 u52 52) u116 116),Z1765,Z1765⟩,(R u126 Z2807 126),(R (R Z4822 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4925,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z6080,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1818,Z2855⟩,⟨⟨Z334,(R (R Z5336 u29 29) u93 93),Z334,Z334⟩,⟨(R (R Z1070 u69 69) u93 93),Z6336,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R u104 (R u102 Z2070 102) 104),(R u126 Z3197 126)⟩,⟨⟨Z522,(R (R Z5553 u29 29) u93 93),Z522,Z522⟩,⟨(R u84 Z1226 84),Z6616,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2291 u106 106),Z3472⟩,⟨⟨Z663,(R (R Z5784 u42 42) u106 106),Z663,Z663⟩,⟨(R u63 Z1562 63),Z7185,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 Z2548 121),Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4992 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z881,Z6148,Z881,Z881⟩,(R Z1868 u116 116),(R u104 Z2914 104)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5422 u29 29) u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1123,Z6386,Z1123,Z1123⟩,(R u121 Z2126 121),(R u126 Z3305 126)⟩,⟨⟨Z551,(R (R Z5582 u29 29) u93 93),Z551,Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6672,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2401,Z3546⟩,⟨⟨(R u7 Z710 7),Z5866,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1649 92),(R (R Z7484 u52 52) u116 116),(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2632,Z3860⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R (R (R Z5225 u29 29) u42 42) u93 93) u106 106),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z917,Z6218,Z917,Z917⟩,(R u104 (R u102 Z1951 102) 104),(R u121 Z2959 121)⟩,⟨⟨Z440,(R (R Z5470 u42 42) u106 106),Z440,Z440⟩,⟨(R u7 Z1149 7),Z6450,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2222,Z3341⟩,⟨⟨(R u92 Z580 92),Z5643,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R Z1364 u28 28),Z6760,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2440,Z3616⟩,⟨⟨(R u71 Z748 71),Z5988,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z7727,Z1706,Z1706⟩,Z2719,Z4746⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5274 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6280,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u104 (R u71 Z2012 71) 104),(R u57 Z3033 57)⟩,⟨⟨(R Z488 u106 106),(R (R Z5516 u29 29) u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1198,Z6518,Z1198,Z1198⟩,Z2252,Z3413⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R (R Z5762 u42 42) u106 106),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6978,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u104 Z2497 104),Z3722⟩,⟨⟨Z788,Z6036,Z788,Z788⟩,(R Z1788 u3 3),(R u126 (R u102 Z2815 102) 126),Z4830⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4942 u42 42) u106 106),Z35,Z35⟩,⟨(R u1 Z825 1),(R (R Z6096 u52 52) u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1833,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5353 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1075 u69 69) u93 93),Z6348,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R u104 Z2074 104),(R u126 Z3204 126)⟩,⟨⟨Z531,(R (R Z5561 u29 29) u93 93),Z531,Z531⟩,⟨(R u57 Z1239 57),Z6632,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u46 Z2297 46),Z3498⟩,⟨⟨Z679,Z5800,Z679,Z679⟩,⟨(R (R Z1602 u93 93) u127 127),Z7261,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2560,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5014 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R (R Z6164 u52 52) u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1893 u5 5) u38 38),(R u57 Z2947 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z5426 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1127,Z6400,Z1127,Z1127⟩,Z2194,Z3318⟩,⟨⟨Z559,(R (R Z5610 u42 42) u106 106),Z559,Z559⟩,⟨(R u92 Z1317 92),(R (R Z6696 u52 52) u116 116),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u63 Z2409 63),Z3563⟩,⟨⟨(R u7 Z719 7),Z5958,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z7537 u52 52) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2652,Z3864⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5231 u29 29) u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z6228 u52 52) u116 116),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u104 (R u102 Z1963 102) 104),(R u121 Z2963 121)⟩,⟨⟨Z451,Z5479,Z451,Z451⟩,⟨(R u71 Z1165 71),Z6468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2236,Z3355⟩,⟨⟨Z587,(R (R Z5664 u42 42) u106 106),Z587,Z587⟩,⟨(R u92 Z1372 92),Z6802,(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R Z2452 u127 127),Z3632⟩,⟨⟨Z758,Z6000,Z758,Z758⟩,⟨(R (R Z1734 u38 38) u42 42),Z7791,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2761,Z4782⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5283,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z6292,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u71 Z2019 71),(R u121 Z3058 121)⟩,⟨⟨(R Z492 u106 106),(R (R (R (R Z5522 u29 29) u42 42) u93 93) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1205 u20 20),(R (R Z6528 u52 52) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2262,Z3427⟩,⟨⟨Z632,(R (R Z5768 u42 42) u106 106),Z632,Z632⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z7032 u52 52) u116 116),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2507,Z3729⟩,⟨⟨Z795,Z6044,Z795,Z795⟩,Z1794,Z2826,(R (R Z4861 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4866 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,Z6056,Z800,Z800⟩,Z1805,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z320 71),(R (R Z5313 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1046 u5 5),Z6316,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u104 (R u102 Z2058 102) 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z514 u3 3),(R (R (R (R Z5544 u29 29) u42 42) u93 93) u106 106),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u84 Z1213 84),Z6588,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2274,Z3443⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5775 u42 42) u106 106),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u126 Z1544 126),Z7119,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2522 57),Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4969 u29 29) u42 42) u93 93) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z6116,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 Z1849 104),(R Z2877 u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z5377 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1088,Z6360,Z1088,Z1088⟩,(R u57 Z2097 57),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z543 u67 67),(R (R Z5570 u29 29) u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u121 Z1271 121),(R (R Z6646 u52 52) u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2342 u110 110),Z3517⟩,⟨⟨(R Z700 u110 110),Z5821,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1614,(R (R Z7288 u52 52) u116 116),Z1614,Z1614⟩,Z2596,Z3832⟩⟩,⟨⟨⟨Z141,(R (R Z5019 u42 42) u106 106),Z141,Z141⟩,⟨(R u84 Z902 84),Z6184,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u102 Z1900 102),(R u121 Z2952 121)⟩,⟨⟨(R u65 Z422 65),Z5445,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z6424,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2207,Z3323⟩,⟨⟨(R Z571 u28 28),Z5617,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1341,Z6708,Z1341,Z1341⟩,(R u63 Z2418 63),Z3574⟩,⟨⟨(R u71 Z733 71),Z5970,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z7630 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2659,Z3881⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5244,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u84 Z948 84),Z6244,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1992 7),Z3018⟩,⟨⟨(R Z462 u42 42),Z5504,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1174 71),(R (R Z6488 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2241,Z3376⟩,⟨⟨(R u92 Z592 92),(R (R Z5754 u42 42) u106 106),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1384,(R (R Z6867 u52 52) u116 116),Z1384,Z1384⟩,Z2461,Z3649⟩,⟨⟨Z777,Z6016,Z777,Z777⟩,⟨(R u102 Z1751 102),(R (R Z7828 u52 52) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u126 Z2800 126),(R (R Z4813 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,Z6074,Z808,Z808⟩,(R Z1815 u67 67),(R u63 Z2843 63)⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5330 u29 29) u42 42) u93 93) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1053,Z6326,Z1053,Z1053⟩,(R u104 (R u102 Z2067 102) 104),(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z518 u3 3),(R (R (R (R Z5548 u29 29) u42 42) u93 93) u106 106),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u84 Z1221 84),Z6600,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2285,Z3469⟩,⟨⟨(R u46 Z656 46),(R (R Z5780 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1558,(R (R Z7168 u52 52) u116 116),Z1558,Z1558⟩,(R u121 Z2542 121),Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4981 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z6136,Z859,Z859⟩,(R u104 Z1857 104),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5418 u29 29) u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1107,Z6374,Z1107,Z1107⟩,(R u121 Z2121 121),(R u126 Z3301 126)⟩,⟨⟨Z547,(R (R Z5578 u29 29) u93 93),Z547,Z547⟩,⟨Z1288,Z6664,Z1288,Z1288⟩,(R u62 (R u46 Z2351 46) 62),Z3524⟩,⟨⟨(R Z704 u110 110),Z5858,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 Z1637 92),Z7407,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R Z2612 u116 116),Z3854⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5220,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u84 Z906 84),Z6206,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1911,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5467 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R (R Z6442 u52 52) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2217,Z3335⟩,⟨⟨Z577,Z5633,Z577,Z577⟩,⟨Z1360,Z6739,Z1360,Z1360⟩,Z2432,Z3609⟩,⟨⟨(R u71 Z742 71),Z5980,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z7682,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2663 u116 116),Z3886⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5270 u42 42) u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z997 84),Z6264,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1997 7),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z477,(R (R Z5513 u29 29) u93 93),Z477,Z477⟩,⟨Z1184,Z6506,Z1184,Z1184⟩,Z2249,Z3385⟩,⟨⟨Z606,(R (R Z5758 u42 42) u106 106),Z606,Z606⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6913,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2487,Z3663⟩,⟨⟨Z783,(R (R Z6024 u52 52) u116 116),Z783,Z783⟩,⟨Z1771,(R (R Z7852 u52 52) u116 116),Z1771,Z1771⟩,(R u126 Z2809 126),(R (R Z4823 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4927 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z6090,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1820,Z2857⟩,⟨⟨(R u7 Z335 7),(R (R Z5337 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1072 u69 69),Z6340,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u104 (R u102 Z2071 102) 104),(R u126 Z3199 126)⟩,⟨⟨Z523,(R (R Z5554 u29 29) u93 93),Z523,Z523⟩,⟨(R u84 Z1227 84),Z6620,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2292 u106 106),Z3488⟩,⟨⟨(R u46 Z665 46),(R (R Z5786 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1574 u29 29),Z7193,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u121 Z2550 121),Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4994,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,Z6154,Z882,Z882⟩,Z1871,(R Z2926 u116 116)⟩,⟨⟨Z387,(R (R Z5423 u29 29) u93 93),Z387,Z387⟩,⟨Z1124,Z6392,Z1124,Z1124⟩,(R u121 Z2128 121),(R u126 Z3306 126)⟩,⟨⟨Z553,(R (R Z5588 u42 42) u106 106),Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6690,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2402,Z3547⟩,⟨⟨(R u7 Z713 7),Z5869,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,Z7508,Z1656,Z1656⟩,(R Z2634 u52 52),Z3861⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5227 u29 29) u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z932,Z6220,Z932,Z932⟩,(R u104 (R u102 Z1954 102) 104),(R u121 Z2960 121)⟩,⟨⟨Z441,(R (R Z5471 u42 42) u106 106),Z441,Z441⟩,⟨(R u71 Z1158 71),Z6452,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2223,Z3351⟩,⟨⟨Z581,Z5644,Z581,Z581⟩,⟨(R Z1365 u28 28),(R (R Z6762 u52 52) u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2448 u127 127),Z3617⟩,⟨⟨(R u71 Z749 71),Z5994,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R Z7774 u52 52) u116 116),Z1712,Z1712⟩,Z2735,Z4749⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5275 u42 42) u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6284,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u104 (R u71 Z2013 71) 104),(R u57 Z3034 57)⟩,⟨⟨(R Z489 u106 106),(R (R Z5517 u29 29) u93 93),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1202,Z6520,Z1202,Z1202⟩,Z2259,Z3422⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z5763 u42 42) u106 106),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6988,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u104 Z2498 104),Z3725⟩,⟨⟨Z790,Z6038,Z790,Z790⟩,(R Z1789 u3 3),(R u126 Z2816 126),(R (R Z4839 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4952 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),Z6100,(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1842 u52 52),(R Z2873 u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z5373 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,Z6352,Z1076,Z1076⟩,(R u104 Z2075 104),(R u126 Z3206 126)⟩,⟨⟨Z535,(R (R Z5562 u29 29) u93 93),Z535,Z535⟩,⟨(R u57 Z1244 57),Z6638,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u46 Z2299 46),Z3500⟩,⟨⟨Z680,Z5804,Z680,Z680⟩,⟨(R (R Z1603 u93 93) u127 127),Z7262,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5015 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z6168,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1894 u5 5) u38 38),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z398 1),(R (R Z5427 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1128,Z6404,Z1128,Z1128⟩,Z2196,Z3319⟩,⟨⟨Z561,(R (R Z5611 u42 42) u106 106),Z561,Z561⟩,⟨(R u92 Z1325 92),Z6698,(R u92 Z1325 92),(R u92 Z1325 92)⟩,(R u63 Z2411 63),Z3564⟩,⟨⟨(R u7 Z720 7),Z5960,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z7601,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2655,Z3866⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5232 u29 29) u93 93),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z942 u3 3) u20 20),Z6232,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u104 (R u102 Z1966 102) 104),(R u121 Z2964 121)⟩,⟨⟨Z452,Z5481,Z452,Z452⟩,⟨(R u71 Z1167 71),Z6472,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2237,Z3357⟩,⟨⟨(R u92 Z588 92),(R (R Z5665 u42 42) u106 106),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 Z1373 92),Z6830,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R Z2453 u127 127),Z3633⟩,⟨⟨Z764,Z6002,Z764,Z764⟩,⟨(R Z1736 u42 42),(R (R Z7792 u52 52) u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2766,(R (R Z4785 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5288,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6296,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2021 71),(R u121 Z3059 121)⟩,⟨⟨Z493,(R (R Z5524 u29 29) u93 93),Z493,Z493⟩,⟨Z1206,Z6532,Z1206,Z1206⟩,(R Z2263 u42 42),Z3428⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5769 u42 42) u106 106),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u92 Z1443 92),Z7044,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u57 Z2509 57),Z3754⟩,⟨⟨Z796,Z6046,Z796,Z796⟩,Z1796,(R u63 Z2827 63),(R (R Z4862 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27094 ok27094)
