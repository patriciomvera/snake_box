import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36624 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 666609712812425228) (lf 90117)) (node (lf 1417261) (lf 9150611964845915668504) (lf 972881979022753840) (lf 1417261)) (node (lf 62127843385361) (lf 1035933474257272896) (lf 62127843385361) (lf 62127843385361)) (node (lf 202317723713616) (lf 137999044624410) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 9887652990688889487364) (lf 981883680853491723) (lf 765693303332274196) (lf 9887652990688889487364)) (node (lf 12685058197) (lf 119858310889516) (lf 12685058197) (lf 12685058197)) (node (lf 48934106603545) (lf 1008923970718318676) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007277) (lf 134706147213350) (lf 2007277) (lf 2007277))) (node (node (lf 10268876947) (lf 128652189450324) (lf 118753161642006) (lf 10268876947)) (node (lf 34638576148511) (lf 125356405981236) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708973726) (lf 126458870415456) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277089) (lf 1130534362313244752) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 7379508360984463310872) (lf 936853181466918944) (lf 6375596059)) (node (lf 48933166964745) (lf 126456051843126) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081639) (lf 137998104920076) (lf 16712081639) (lf 16712081639)) (node (lf 3162443) (lf 130849265942536) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597573) (lf 1105931) (lf 882782497342144524) (lf 1597573)) (node (lf 1433647) (lf 819749695819005996) (lf 7969876249829001691198) (lf 1433647)) (node (lf 123709085524113) (lf 8412724209487914467392) (lf 123709085524113) (lf 123709085524113)) (node (lf 1666396739890462770) (lf 16442245152) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 1008906381149601846) (lf 882786895388786708) (lf 1302673)) (node (lf 12953510041) (lf 819754093865517108) (lf 12953510041) (lf 12953510041)) (node (lf 66526426767385) (lf 1053967664244621396) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 16442245168) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 1035947767908483083) (lf 936842186350477334) (lf 1253401)) (node (lf 175926223028272) (lf 8265006136212335362102) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909264) (lf 131956831289446) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244331) (lf 936825693675814920) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516176400) (lf 7896044216647034552344) (lf 1071975465952673824) (lf 10625756967207516176400)) (node (lf 12175328513094792527882) (lf 8486403096093294919738) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 137998641659924) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 4697931784) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 1053925884748972056) (lf 765688905285812236) (lf 1409392645)) (node (lf 62126769446957) (lf 102266124582956) (lf 972891874627551302) (lf 62126769446957)) (node (lf 14698569875) (lf 136352327729216) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 16844718116) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 1035930177937129530) (lf 7674701299961603538964) (lf 3288473613)) (node (lf 1531963) (lf 8043645206227906461748) (lf 1531963) (lf 1531963)) (node (lf 6376087579) (lf 8412724221582542372950) (lf 6376087579) (lf 6376087579)) (node (lf 3293449) (lf 1130517868430622782) (lf 3293449) (lf 3293449))) (node (node (lf 14496768148) (lf 1080989263955099748) (lf 118753161953302) (lf 14496768148)) (node (lf 1613893) (lf 1008906378532257846) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 16844619784) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 999880487445102600) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 105563317338136) (lf 118753161953316) (lf 55528894341157)) (node (lf 15906513093) (lf 117660227125306) (lf 15906513093) (lf 15906513093)) (node (lf 1941739) (lf 137999044263958) (lf 1941739) (lf 1941739)) (node (lf 3506533) (lf 118753161773064) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40133852274697) (lf 1008900883591462956) (lf 81366276554772) (lf 40133852274697)) (node (lf 12550840499) (lf 1053936877918912556) (lf 12550840499) (lf 12550840499)) (node (lf 65426780905495) (lf 119860189937736) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161176) (lf 138000118136870) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 981894678989979720) (lf 8191291198819703324692) (lf 5570224147)) (node (lf 12685107381) (lf 1080962874132299828) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 8486529214475047567450) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 134704133701702) (lf 3277077) (lf 3277077))) (node (node (lf 10403094669) (lf 16644104312) (lf 4697915424) (lf 10403094669)) (node (lf 47834058006599) (lf 8634058111277509328950) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820260036) (lf 138002668584968) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473729) (lf 84664543035400) (lf 3473729) (lf 3473729))) (node (node (lf 90067113590792198824411146) (lf 8043744270026546003992) (lf 114354578571302) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8855491099955487916090) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 134704133701654) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408241) (lf 111055641034760) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548871) (lf 83571943604235) (lf 666609713886167052) (lf 548871)) (node (lf 26941055082509) (lf 8855491081263790243864) (lf 972885277557686320) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 12885590080) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107217) (lf 1130525562596212762) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11610988677) (lf 1116991672695062580) (lf 909808493555613716) (lf 11610988677)) (node (lf 34638307581975) (lf 8855446056262632734764) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1080981565829988436) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018097) (lf 1130511270018580522) (lf 17249018097) (lf 17249018097))) (node (node (lf 12147925125) (lf 688135) (lf 3221520406) (lf 12147925125)) (node (lf 106115691405487) (lf 131953475846196) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1130534363252768862) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 98966247473176) (lf 936856480001851424) (lf 12819095707)) (node (lf 48933703852041) (lf 136351656640566) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040039) (lf 137998105100300) (lf 2040039) (lf 2040039)) (node (lf 3293515) (lf 104457765683208) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 819738704125280280) (lf 1071933684510277644) (lf 1597575)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7969903271426765963326) (lf 7449485359)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 134704133701664) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 1035927978913873974) (lf 999880487445250068) (lf 1433739)) (node (lf 16711606425) (lf 8412535051706494795828) (lf 16711606425) (lf 16711606425)) (node (lf 136903762043033) (lf 1080990361923141716) (lf 136903762043033) (lf 136903762043033)) (node (lf 3318163) (lf 134704133701680) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 1117012563415990362) (lf 114354578391062) (lf 18143619768329)) (node (lf 17248559295) (lf 8855301946572114755638) (lf 17248559295) (lf 17248559295)) (node (lf 140752589619408) (lf 136355146301546) (lf 140752589619408) (lf 140752589619408)) (node (lf 3440941) (lf 81365337014280) (lf 3440941) (lf 3440941))) (node (node (lf 3422855203) (lf 8633913979596758794264) (lf 130849265991716) (lf 3422855203)) (node (lf 14698504387) (lf 981886979388637242) (lf 14698504387) (lf 14698504387)) (node (lf 1630363545429098538) (lf 1130496974890811412) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3162463) (lf 122052099227656) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630683653) (lf 10201653272) (lf 999876089398738956) (lf 4630683653)) (node (lf 11216124826914795126800) (lf 8486367059599694495788) (lf 8191327260602071187536) (lf 11216124826914795126800)) (node (lf 5973385285) (lf 1026930672914825288) (lf 5973385285) (lf 5973385285)) (node (lf 8121147479) (lf 138001863180324) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 12483354682) (lf 7969876226739257507860) (lf 5435957257)) (node (lf 1414162721943142426) (lf 8855301945472603127860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909905995) (lf 8486529212276024311894) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 134703328313412) (lf 3244301) (lf 3244301))) (node (node (lf 10404224882845061103626) (lf 1053968763756265483) (lf 972891874627551254) (lf 10404224882845061103626)) (node (lf 55531042054213) (lf 1080963973643927606) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 138000118136840) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 2416099336) (lf 3522871) (lf 3522871))) (node (node (lf 10773348927599370608674) (lf 8265042148516679974936) (lf 999917870841004068) (lf 10773348927599370608674)) (node (lf 129756332376260) (lf 8412724206189379584058) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177901) (lf 16844619798) (lf 16175177901) (lf 16175177901)) (node (lf 3457383) (lf 104458302767112) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205143287027277830) (lf 1053936877918584843) (lf 882786895388655636) (lf 9740205143287027277830)) (node (lf 12282388643) (lf 8043744281021662281772) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 9150611991234194735176) (lf 122610110882003) (lf 122610110882003)) (node (lf 2105593) (lf 138001460477990) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 882790193923571734) (lf 12013756563)) (node (lf 12953559213) (lf 8265105214304626065460) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 125358956118106) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 138003608223814) (lf 3277079) (lf 3277079))) (node (node (lf 10335977612) (lf 6862963498122637312024) (lf 107756703236128) (lf 10335977612)) (node (lf 56630687948871) (lf 8412724203990356328502) (lf 56630687948871) (lf 56630687948871)) (node (lf 65428391780423) (lf 138003608223752) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195205) (lf 909811792090447880) (lf 3195205) (lf 3195205))) (node (node (lf 102815948431523) (lf 8855401009271242670104) (lf 972888576092618790) (lf 102815948431523)) (node (lf 14027448523) (lf 900825484228100160) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 134705073340438) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539313) (lf 130849266253832) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286739) (lf 109960223064075) (lf 7453151215494289850380) (lf 286739)) (node (lf 103915460059277) (lf 136349643374616) (lf 118753161953328) (lf 103915460059277)) (node (lf 16174948559) (lf 8634040102376557953088) (lf 16174948559) (lf 16174948559)) (node (lf 16175177937) (lf 16441983008) (lf 16175177937) (lf 16175177937))) (node (node (lf 647185) (lf 12080734260) (lf 1071938082556870676) (lf 647185)) (node (lf 11437512780695877238806) (lf 9150611975841031946284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 1053962166686400596) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952513) (lf 1130517867088445482) (lf 17248952513) (lf 17248952513))) (node (node (lf 30238650343447) (lf 1008923973335646294) (lf 118753161674774) (lf 30238650343447)) (node (lf 7084410014100092207262) (lf 8043618185729653817398) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510288929) (lf 8855473108646722584676) (lf 6510288929) (lf 6510288929)) (node (lf 3162407) (lf 76967961526280) (lf 3162407) (lf 3162407))) (node (node (lf 35736342749209) (lf 8043600154838469885976) (lf 111055641034784) (lf 35736342749209)) (node (lf 12101460473106039078920) (lf 8412580091001303466042) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974501) (lf 1103500665357533196) (lf 1974501) (lf 1974501)) (node (lf 3244369) (lf 114354578292744) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 900803497418096664) (lf 76969035431948) (lf 1597587)) (node (lf 4228243495) (lf 100067101294636) (lf 909834881834991684) (lf 4228243495)) (node (lf 6107619411) (lf 8855464081656258527296) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 134705073340448) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 12214255623) (lf 765693305211404308) (lf 1695879)) (node (lf 1482905) (lf 837768492375031860) (lf 1482905) (lf 1482905)) (node (lf 1117015867454570696) (lf 15704342612) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3482023) (lf 138003608223792) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 1026943867054456839) (lf 999903577189629974) (lf 48930482233365)) (node (lf 5033730115) (lf 8412616117599299239990) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 134700106678280) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 81366410756104) (lf 3211569) (lf 3211569))) (node (node (lf 6644097059) (lf 864774696976515096) (lf 936853181466918948) (lf 6644097059)) (node (lf 129207314768067) (lf 1053944574500307002) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 1130507970007253012) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342687) (lf 93463186325512) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 819749699241558060) (lf 855760899712466956) (lf 13221666949)) (node (lf 1466419) (lf 8633977040986658373676) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 13422461000) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 138002265882660) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 963875882433953856) (lf 936830091722801172) (lf 14026940557)) (node (lf 103916399583387) (lf 8043681235024925491252) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 8634112172065223917654) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 1103500669115629636) (lf 3211535) (lf 3211535))) (node (node (lf 12550660251) (lf 15435874315) (lf 882790193923620890) (lf 12550660251)) (node (lf 13490495683) (lf 8265105215404137693238) (lf 13490495683) (lf 13490495683)) (node (lf 195719848542276) (lf 138001460477960) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473723) (lf 104457765568520) (lf 3473723) (lf 3473723))) (node (node (lf 56628540137507) (lf 963853888913047576) (lf 972881979022753830) (lf 56628540137507)) (node (lf 129756332327052) (lf 9150593969139103825978) (lf 129756332327052) (lf 129756332327052)) (node (lf 1957999) (lf 16442064918) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 999903577189629960) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 11543085063) (lf 972858889278242836) (lf 614411)) (node (lf 6863008549520194945170) (lf 8855401020266358947884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568621101266) (lf 126457259802696) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056411) (lf 134703730999334) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122323) (lf 117656804573268) (lf 999883785980035094) (lf 46732801122323)) (node (lf 1548461) (lf 8855419039062914973748) (lf 1548461) (lf 1548461)) (node (lf 123710025195727) (lf 9150639022727563657306) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 1130517869235929162) (lf 3162395) (lf 3162395))) (node (node (lf 12617678988) (lf 8264916047727113371672) (lf 122052099227680) (lf 12617678988)) (node (lf 98531217821735768226848774) (lf 9150593966940080570422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219142) (lf 134699569905676) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227975) (lf 3221487624) (lf 3227975) (lf 3227975))) (node (node (lf 129204361715875) (lf 8634058094784834912280) (lf 93463186374698) (lf 129204361715875)) (node (lf 16040714443) (lf 8486403099391829803072) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913796814) (lf 137999044313114) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3252619) (lf 1071967769371164680) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 125353386082315) (lf 8781316788803793485836) (lf 1106053)) (node (lf 129753983303820) (lf 8264952087519248678956) (lf 999917870841004080) (lf 129753983303820)) (node (lf 16175079633) (lf 8412697187890150195264) (lf 16175079633) (lf 16175079633)) (node (lf 974899) (lf 16442064928) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 100064618512438) (lf 936830091722522644) (lf 647215)) (node (lf 1499317) (lf 128654404042796) (lf 1499317) (lf 1499317)) (node (lf 66526426865689) (lf 1080987063388209236) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 1130534359763107882) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 4697931798) (lf 84022336846697872777953286)) (node (lf 864796144030826654) (lf 102266795671606) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025179345) (lf 131956697071716) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 76969035268104) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808763408) (lf 9150404799263056248856) (lf 936859778536783904) (lf 10625612834976808763408)) (node (lf 1663051) (lf 105565599039546) (lf 1663051) (lf 1663051)) (node (lf 2040049) (lf 1130534357749841932) (lf 2040049) (lf 2040049)) (node (lf 3391829) (lf 93461307244552) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 1008889888475185176) (lf 936825693675978764) (lf 872488965)) (node (lf 16040452267) (lf 8043618180232095678508) (lf 7969903274725300846660) (lf 16040452267)) (node (lf 14698602707) (lf 126456722931776) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 16441983012) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 102260219002891) (lf 909808493555744788) (lf 7600842271574581133446)) (node (lf 2040001) (lf 102266661453876) (lf 2040001) (lf 2040001)) (node (lf 9150593986187843141784) (lf 8412697199984778100822) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178761) (lf 134702925660222) (lf 3178761) (lf 3178761))) (node (node (lf 10330573011789929414664) (lf 1053965467167572064) (lf 999906875724562454) (lf 10330573011789929414664)) (node (lf 6644359235) (lf 9150485880549023481910) (lf 6644359235) (lf 6644359235)) (node (lf 7181459491) (lf 137999044263944) (lf 7181459491) (lf 7181459491)) (node (lf 3326257) (lf 81368558239752) (lf 3326257) (lf 3326257))) (node (node (lf 124256760709283) (lf 8412580072309605793816) (lf 936856480001851428) (lf 124256760709283)) (node (lf 14027415693) (lf 8412679170193105797178) (lf 14027415693) (lf 14027415693)) (node (lf 9224444023324234301610) (lf 1130514567077117972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375461) (lf 107756703318024) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 94563637493771) (lf 8191237151226128269324) (lf 188423)) (node (lf 3959873587) (lf 981879282807242796) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 8634040106774604464200) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 134705073340452) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 12886007872) (lf 7674755343157132083220) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 1008905279020630068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 131955757547606) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 1103512763743715396) (lf 3326223) (lf 3326223))) (node (node (lf 14698373275) (lf 15704342539) (lf 972862187813519386) (lf 14698373275)) (node (lf 15369543813) (lf 9150548930943806783542) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 16844898312) (lf 195719848296484) (lf 195719848296484)) (node (lf 3350935) (lf 114354578178056) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912193109417990) (lf 1053925882802634776) (lf 972885277557686310) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 125356808634426) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897103) (lf 138001863180310) (lf 62129856897103) (lf 62129856897103)) (node (lf 3285391) (lf 936856480001851400) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1663115) (lf 900818890580885556) (lf 7674539170375017906196) (lf 1663115)) (node (lf 169328347856916) (lf 8412697176895033917484) (lf 169328347856916) (lf 169328347856916)) (node (lf 1777753) (lf 9150666034429723279432) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 134704670638118) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122309) (lf 125351037141003) (lf 104457765650454) (lf 46732801122309)) (node (lf 35738356244511) (lf 8486511179185817124916) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245099727) (lf 8634103170363527299168) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293467) (lf 1103512764146368586) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 8855211858086892765208) (lf 4698013728) (lf 4228128799)) (node (lf 48933166964805) (lf 8855464076158700388406) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 134699569954828) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 111055640723464) (lf 3408201) (lf 3408201))) (node (node (lf 8633859947400709554314) (lf 123155503644696) (lf 882798990151155754) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 109964048269376) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317645164718) (lf 134700509560858) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3449251) (lf 999917870841004040) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 666609713080860684) (lf 155653)) (node (lf 26941055131685) (lf 125354526933016) (lf 1071961172301299760) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1053947873035190336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 202317723713584) (lf 1130514567479771162) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 9731940485) (lf 1026919680147488820) (lf 81367081943060) (lf 9731940485)) (node (lf 1098981675319574676) (lf 8412724198492798189612) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348809) (lf 1026938369496236116) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007229) (lf 138004682096678) (lf 2007229) (lf 2007229))) (node (node (lf 12147925139) (lf 131950455947348) (lf 122052099178518) (lf 12147925139)) (node (lf 96111964126363120197550110) (lf 126455917625396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 8855491120846208843872) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293473) (lf 1103503968992739416) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 810731501447970840) (lf 972881979022753824) (lf 4228112407)) (node (lf 48933703852101) (lf 128655075131446) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175128777) (lf 1130507969470382092) (lf 16175128777) (lf 16175128777)) (node (lf 3195211) (lf 2550431752) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138823) (lf 774702707851493400) (lf 76970511745036) (lf 1138823)) (node (lf 3288719403) (lf 7896026213243641315372) (lf 936853181466984510) (lf 3288719403)) (node (lf 132506252353681) (lf 8486511185782886891584) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 16844898336) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 1026920777309929479) (lf 81368558387220) (lf 1433745)) (node (lf 16711688375) (lf 7896026217641687826484) (lf 16711688375) (lf 16711688375)) (node (lf 123709622509769) (lf 1080989262411497556) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 16844898352) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 972870983906312214) (lf 18143619768341)) (node (lf 175926223028256) (lf 8412580088802280210486) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709958062288) (lf 136354877866086) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260715) (lf 972854491231649800) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 8264979098121896673304) (lf 93461307244580) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 8855337977568157040698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 134700106809364) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408215) (lf 111055640772616) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 1080947482513244184) (lf 76970511876108) (lf 2483134469)) (node (lf 62125695672337) (lf 864785692092792876) (lf 999917870841004102) (lf 62125695672337)) (node (lf 981902380672499858) (lf 963880277192114248) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007269) (lf 134702925594660) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 1053944574500093963) (lf 882786895523250196) (lf 5435957261)) (node (lf 34638576050203) (lf 8265006135112823734324) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586635) (lf 8634085150467459645526) (lf 6107586635) (lf 6107586635)) (node (lf 3326217) (lf 1130522266477199422) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 1080989262411497483) (lf 122052099489814) (lf 1269787)) (node (lf 46734143692867) (lf 1026920777310175286) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 16441982984) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 1071938082556772360) (lf 3506485) (lf 3506485))) (node (node (lf 55528357404677) (lf 900803493995544600) (lf 122052099489828) (lf 55528357404677)) (node (lf 14027366541) (lf 8265123232001670463546) (lf 14027366541) (lf 14027366541)) (node (lf 15906726061) (lf 16441933846) (lf 15906726061) (lf 15906726061)) (node (lf 3539301) (lf 122052099309576) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9739988966106397196292) (lf 1026915282100977708) (lf 81366410772500) (lf 9739988966106397196292)) (node (lf 12148170915) (lf 1080958476085788716) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 9150593976835685220424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25233924214) (lf 16442064934) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 1008916276754251848) (lf 8781587009179482718228) (lf 10403094675)) (node (lf 12685107373) (lf 1116991671688134708) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 8634103167064992415834) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 138002668585030) (lf 3162391) (lf 3162391))) (node (node (lf 12684845205) (lf 16643981323) (lf 114354578292768) (lf 12684845205)) (node (lf 56630151028807) (lf 8855419040162426601526) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 134704670638088) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 84665616777224) (lf 3522881) (lf 3522881))) (node (node (lf 90068884478223274941366282) (lf 8265105198911463276568) (lf 118753161953318) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 128655343566906) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143666798638) (lf 138002668584982) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3441009) (lf 114354578571272) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 94567060045835) (lf 7010429357724455305228) (lf 155659)) (node (lf 1351106279510458404) (lf 128653061865496) (lf 999906875724562480) (lf 1351106279510458404)) (node (lf 12396716473473078722576) (lf 8265105220901695832128) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17248952559) (lf 1130534358689366042) (lf 17248952559) (lf 17248952559))) (node (node (lf 1155205) (lf 12080021511) (lf 936830091722489876) (lf 1155205)) (node (lf 65424633159703) (lf 9150593961442522431532) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 1117010363385823316) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018081) (lf 138000118366250) (lf 17249018081) (lf 17249018081))) (node (node (lf 810731505810817156) (lf 1106004) (lf 107756703219734) (lf 810731505810817156)) (node (lf 106115691405471) (lf 136351522422836) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 131956428636256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 666609712007053320) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 7379517368183718068248) (lf 972885277557686304) (lf 14966579355)) (node (lf 12101460473106039095364) (lf 7379562422871689527354) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892553) (lf 1103492968776024076) (lf 1892553) (lf 1892553)) (node (lf 3342667) (lf 107756703219720) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 837753102634795032) (lf 693631313126834188) (lf 1335435)) (node (lf 3154468903) (lf 8486322023603420708908) (lf 7969930293024530235454) (lf 3154468903)) (node (lf 6107603027) (lf 123158187999296) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 138002668584992) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 1080963973643681799) (lf 1071938082556919828) (lf 1695883)) (node (lf 1581237) (lf 8855256909476329340980) (lf 1581237) (lf 1581237)) (node (lf 136904298930377) (lf 15435874388) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326211) (lf 138002668585008) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233367) (lf 14630469639) (lf 118753161773078) (lf 48930482233367)) (node (lf 140750441922748) (lf 105565330604086) (lf 140750441922748) (lf 140750441922748)) (node (lf 1859683) (lf 136355548954736) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 693635708220506120) (lf 3457325) (lf 3457325))) (node (node (lf 6644080675) (lf 8855274908481676066840) (lf 93463186325540) (lf 6644080675)) (node (lf 15772246211) (lf 1008908577555513402) (lf 15772246211) (lf 15772246211)) (node (lf 1630361895557480490) (lf 134700106907668) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3244383) (lf 130849265991688) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 10200743947) (lf 76970511958028) (lf 4630814725)) (node (lf 91882494649641645491191824) (lf 105564659515436) (lf 8781623070961850581072) (lf 91882494649641645491191824)) (node (lf 5973385237) (lf 1053952271081701448) (lf 5973385237) (lf 5973385237)) (node (lf 8121147447) (lf 16442245156) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 12482723851) (lf 8191237155624174780436) (lf 3288604689)) (node (lf 11584834533905444192282) (lf 105565196386356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909840411) (lf 8634103164865969160278) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 138001863196740) (lf 3260685) (lf 3260685))) (node (node (lf 10404368998033136959498) (lf 1080990363466727526) (lf 999913472794427414) (lf 10404368998033136959498)) (node (lf 55531042021381) (lf 1116992771199762486) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 16442064904) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 2550317064) (lf 3359035) (lf 3359035))) (node (node (lf 10773348923200854310916) (lf 8633977029991542095896) (lf 104457765781542) (lf 10773348923200854310916)) (node (lf 114362766885004) (lf 8486511182484352008250) (lf 114362766885004) (lf 114362766885004)) (node (lf 1941733) (lf 16441982998) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 909831583300042760) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106507) (lf 1053936880133685292) (lf 81368558256148) (lf 106507)) (node (lf 12282388627) (lf 8265105209906579554348) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 125357748158536) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018073) (lf 138001863180326) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161240211) (lf 13422362631) (lf 84667093172246) (lf 14161240211)) (node (lf 1581245) (lf 8412679166894570913844) (lf 1581245) (lf 1581245)) (node (lf 12913153249393488019486) (lf 8855473103149164445786) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293463) (lf 134706147213382) (lf 3293463) (lf 3293463))) (node (node (lf 12617728148) (lf 7379472332187444281368) (lf 4697931808) (lf 12617728148)) (node (lf 98530627489893313900199942) (lf 8486511180285328752694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65428391780391) (lf 134706147213320) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227973) (lf 936833390257324040) (lf 3227973) (lf 3227973))) (node (node (lf 129204227498147) (lf 9150548914451132366872) (lf 972891874627551270) (lf 129204227498147)) (node (lf 14966989007) (lf 7896107289032050409536) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 138003608223766) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359091) (lf 936859778536783880) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 9060384779) (lf 7674512144379207122956) (lf 548883)) (node (lf 130303739125901) (lf 6715425585324827770924) (lf 122052099489840) (lf 130303739125901)) (node (lf 15101206729) (lf 8855401031261475225664) (lf 15101206729) (lf 15101206729)) (node (lf 17248952529) (lf 16844636192) (lf 17248952529) (lf 17248952529))) (node (node (lf 253963) (lf 864791188308672523) (lf 81366410887188) (lf 253963)) (node (lf 12819292339) (lf 125355869110316) (lf 12819292339) (lf 12819292339)) (node (lf 53332287332377) (lf 14630469716) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 1130522265135022122) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830836387863) (lf 1035945571099918422) (lf 122052099211286) (lf 47830836387863)) (node (lf 864796144299327662) (lf 8264979114614571089974) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510223393) (lf 126459138850916) (lf 6510223393) (lf 6510223393)) (node (lf 3211559) (lf 76968229961736) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293663) (lf 8264961083723387158552) (lf 114354578571296) (lf 53330676293663)) (node (lf 14564270277) (lf 8486367067296275890234) (lf 14564270277) (lf 14564270277)) (node (lf 2040037) (lf 1103503963892465676) (lf 2040037) (lf 2040037)) (node (lf 3293521) (lf 118753161674760) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597603) (lf 83571944095768) (lf 882782497342226444) (lf 1597603)) (node (lf 7449468967) (lf 7379535393577343860780) (lf 936856480001867844) (lf 7449468967)) (node (lf 5839151171) (lf 9150611986836148224064) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 138003608223776) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 12214919222) (lf 7674611227969055965204) (lf 1433759)) (node (lf 2039989) (lf 7896044232040197341236) (lf 2039989) (lf 2039989)) (node (lf 1008925627905540248) (lf 1117024657037197396) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 134706147213360) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 1026943869403299936) (lf 107756837699606) (lf 48929945329673)) (node (lf 5570601027) (lf 8486403093894271664182) (lf 5570601027) (lf 5570601027)) (node (lf 6778806307) (lf 137998641561608) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 81367081844744) (lf 3244337) (lf 3244337))) (node (node (lf 3422904355) (lf 7896071238244798824472) (lf 972881979022753828) (lf 3422904355)) (node (lf 8634058124478159274122) (lf 1080966172667183162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 1103489670777962516) (lf 129207851638955) (lf 129207851638955)) (node (lf 3440993) (lf 936842186350477320) (lf 3440993) (lf 3440993)))) (node (node (node (lf 107762072780933) (lf 837764092583575563) (lf 7969849200743446724620) (lf 107762072780933)) (node (lf 3691421747) (lf 9150485875051465343020) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 8043744296414825070664) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 134704133701668) (lf 16712130775) (lf 16712130775))) (node (node (lf 13959831692) (lf 1035933476472012864) (lf 972858889278636052) (lf 13959831692)) (node (lf 105015911276699) (lf 109963242962996) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868874) (lf 126458199326806) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244303) (lf 1130522266879852612) (lf 3244303) (lf 3244303))) (node (node (lf 14698143899) (lf 1080992560946429963) (lf 84667093221402) (lf 14698143899)) (node (lf 15369543875) (lf 8412679167994082541622) (lf 15369543875) (lf 15369543875)) (node (lf 195719848542244) (lf 134703328296968) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244351) (lf 107756703105032) (lf 3244351) (lf 3244351))) (node (node (lf 56628540203047) (lf 1008889885857841176) (lf 1071961172301299750) (lf 56628540203047)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 16844718102) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539307) (lf 1071961172301299720) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1155211) (lf 11543830572) (lf 999880487445118996) (lf 1155211)) (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 135254427492562) (lf 8855491107652069310536) (lf 135254427492562) (lf 135254427492562)) (node (lf 2056379) (lf 138002265882662) (lf 2056379) (lf 2056379))) (node (node (lf 29138736029701) (lf 119855827861588) (lf 2416181270) (lf 29138736029701)) (node (lf 1564735) (lf 9150566944242804670516) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 128657491050586) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 1130522267282505802) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 8412490000317058220056) (lf 93463186325536) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 123157516910646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 137998104789004) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 104457765650440) (lf 3260743) (lf 3260743))) (node (node (lf 129205167055019) (lf 119856968712216) (lf 999892582073237546) (lf 129205167055019)) (node (lf 16040845519) (lf 8633977051981774651456) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317913796782) (lf 134700509478938) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3375481) (lf 972891874627551240) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 126452897726475) (lf 76967961608204) (lf 1138821)) (node (lf 1062952877763674252) (lf 98967589650476) (lf 1071975465952673840) (lf 1062952877763674252)) (node (lf 15101206673) (lf 8486484164185122619456) (lf 15101206673) (lf 15101206673)) (node (lf 811091) (lf 16844718112) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 100061195714571) (lf 999880487445233684) (lf 81605370723245044590002182)) (node (lf 12282405017) (lf 9150666019036560490540) (lf 12282405017) (lf 12282405017)) (node (lf 66526963769417) (lf 1117015860944044116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 134702925594672) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 1008926172358901850) (lf 114354578309142) (lf 84023517438318590189256710)) (node (lf 860289795624386718) (lf 7379562420672666271798) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490649) (lf 136354743648356) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 882782497342062600) (lf 3326247) (lf 3326247))) (node (node (lf 10625756950164884619280) (lf 100065759117336) (lf 972891874627551264) (lf 10625756950164884619280)) (node (lf 58829979639883) (lf 900822185693216826) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974473) (lf 134700106694676) (lf 1974473) (lf 1974473)) (node (lf 3473749) (lf 3221536776) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 1026904286984699928) (lf 972854491231813644) (lf 1409359877)) (node (lf 16040583343) (lf 8486340038001930223660) (lf 7969930296323065118788) (lf 16040583343)) (node (lf 14430134467) (lf 9150639008433912496192) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 16844636196) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 963872583899070522) (lf 936830091722620948) (lf 1187857)) (node (lf 16711688345) (lf 7379562419573154644020) (lf 16711688345) (lf 16711688345)) (node (lf 1117015867454455960) (lf 8634058128869695373398) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211529) (lf 138001460543550) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421454856) (lf 1117015861950873696) (lf 1071964470836232214) (lf 10330573015638421454856)) (node (lf 13624713411) (lf 109963377180726) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 16441933832) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 909808493555515400) (lf 3375413) (lf 3375413))) (node (node (lf 55528357404707) (lf 8486367048604578218008) (lf 999906875724562468) (lf 55528357404707)) (node (lf 15906463941) (lf 8486466146488078221370) (lf 15906463941) (lf 15906463941)) (node (lf 9224435015574619766954) (lf 1103496267847827476) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391845) (lf 4698013704) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 963864887317676076) (lf 7969903243938975268876) (lf 319495)) (node (lf 3691405347) (lf 1008900880974118956) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 9150548940839411433544) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 138003608223780) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 12885426187) (lf 8191264177221939052564) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 1026919677798547508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794715) (lf 136353804124246) (lf 794715) (lf 794715)) (node (lf 3178773) (lf 1130534361507938372) (lf 3178773) (lf 3178773))) (node (node (lf 120409073901723) (lf 1117024658043895920) (lf 2550431776) (lf 120409073901723)) (node (lf 1026930679425286276) (lf 117659958689846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676963) (lf 134703730999304) (lf 15906676963) (lf 15906676963)) (node (lf 3375425) (lf 118753161560072) (lf 3375425) (lf 3375425))) (node (node (lf 1400875) (lf 1080947480969510936) (lf 999906875724562470) (lf 1400875)) (node (lf 7449747535) (lf 8634112156672061128762) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 16442245142) (lf 62129856897071) (lf 62129856897071)) (node (lf 3309935) (lf 972885277557686280) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155085) (lf 98965106884660) (lf 8191048004439824875540) (lf 1155085)) (node (lf 1387137825643986964) (lf 8634058105779951190060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 131954818023496) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105589) (lf 138003205521446) (lf 2105589) (lf 2105589))) (node (node (lf 10182836929063844724740) (lf 126452897726548) (lf 107756703186966) (lf 10182836929063844724740)) (node (lf 35738356211759) (lf 8634085131775761973300) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099679) (lf 8855464099248444571744) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 1130534361910591562) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 9150359763266782461976) (lf 114354578391072) (lf 6375612447)) (node (lf 40136939708425) (lf 125356540198966) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255904018658) (lf 137998104838156) (lf 135255904018658) (lf 135255904018658)) (node (lf 3424585) (lf 114354578259976) (lf 3424585) (lf 3424585))) (node (node (lf 8633913991695816810634) (lf 8486529178191163850776) (lf 7969876238833885413418) (lf 8633913991695816810634)) (node (lf 62127843434569) (lf 963875879145603136) (lf 62127843434569) (lf 62127843434569)) (node (lf 1076488969238724782) (lf 137999044444186) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3473785) (lf 1071975465952673800) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 666609713215078412) (lf 286725)) (node (lf 26941055131661) (lf 8634112137980363456536) (lf 107756837699632) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 1080969471202066496) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 202317723467824) (lf 1130517866014703642) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187981) (lf 1026919677798285323) (lf 882786895388737556) (lf 1187981)) (node (lf 1499191) (lf 8486511174787770613804) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1035945568885194836) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 138000118186026) (lf 1941693) (lf 1941693))) (node (node (lf 10268876933) (lf 131948912214027) (lf 2550431766) (lf 10268876933)) (node (lf 11732412989545260630046) (lf 128654940913716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926440472734) (lf 9150639026026098540640) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326241) (lf 1130534362850115672) (lf 3326241) (lf 3326241))) (node (node (lf 6375596055) (lf 7896017195049270280216) (lf 107756837699616) (lf 6375596055)) (node (lf 44535120437257) (lf 9150666024534118629430) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974503) (lf 1130511268005314572) (lf 1974503) (lf 1974503)) (node (lf 3244363) (lf 93461307228168) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204359) (lf 774702701744422923) (lf 936825693675896844) (lf 1204359)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 972881979022819390) (lf 3288719399)) (node (lf 8855446076609906933904) (lf 8634085138372831739968) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007267) (lf 134703730999328) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 1026920779659116598) (lf 909808493555662868) (lf 1695889)) (node (lf 1499289) (lf 8043600170231632674868) (lf 1499289) (lf 1499289)) (node (lf 136904298930391) (lf 1117018059967332436) (lf 136904298930391) (lf 136904298930391)) (node (lf 3285391) (lf 134703730999344) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 1080983766396960858) (lf 107756703318038) (lf 13745439023113)) (node (lf 175926222913568) (lf 8486367065097252634678) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589668568) (lf 9150666053121420951658) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309867) (lf 999876089398525960) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 8412553050711841521688) (lf 4697931812) (lf 2617548835)) (node (lf 14698537163) (lf 109963645616186) (lf 14698537163) (lf 14698537163)) (node (lf 61030076604459) (lf 134700106825748) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 114354578309128) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 1080947480969019403) (lf 909804095509151756) (lf 4630618117)) (node (lf 62126769446929) (lf 7896071249239915102252) (lf 1071975465952673862) (lf 62126769446929)) (node (lf 5704933445) (lf 981894675970031688) (lf 5704933445) (lf 5704933445)) (node (lf 2007221) (lf 138001460477988) (lf 2007221) (lf 2007221))) (node (node (lf 2214731785) (lf 1080966172666970123) (lf 7453367392674450538516) (lf 2214731785)) (node (lf 1414164371814629418) (lf 8412580087702768582708) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586587) (lf 8855446079352376918102) (lf 6107586587) (lf 6107586587)) (node (lf 3178765) (lf 1130525565012131902) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 1117018060974129252) (lf 936859778536783894) (lf 50031738740763)) (node (lf 55530236715075) (lf 1035927976699134006) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 16844636168) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 84664140349448) (lf 3522869) (lf 3522869))) (node (node (lf 55528894275589) (lf 7896107267041817853976) (lf 972891874627551268) (lf 55528894275589)) (node (lf 15906513037) (lf 8855419042361449857082) (lf 15906513037) (lf 15906513037)) (node (lf 16175177957) (lf 16844587030) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 130849266073608) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760533807327459983364) (lf 1035922481355735084) (lf 765693303332192276) (lf 79791760533807327459983364)) (node (lf 12148170899) (lf 1116987273641623596) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 123158724870216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 16844718118) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 1026930675263766600) (lf 8191327227616722354196) (lf 12013707411)) (node (lf 1548475) (lf 12080283700) (lf 1548475) (lf 1548475)) (node (lf 52232909938719) (lf 8855464095949909688410) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211543) (lf 134704670638150) (lf 3211543) (lf 3211543))) (node (node (lf 12684845197) (lf 16644137080) (lf 118753161674784) (lf 12684845197)) (node (lf 56630687899719) (lf 9150566945342316298294) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 138003205521416) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 882790193923571720) (lf 3547567) (lf 3547567))) (node (node (lf 90068884532267569981440010) (lf 8412679151501408124952) (lf 122052099489830) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 131953878499386) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143398363182) (lf 134704670638102) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3457393) (lf 118753161953288) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 100064618266635) (lf 7231790286609372577804) (lf 286731)) (node (lf 1351106279510458380) (lf 9150666008041444212760) (lf 111055641034800) (lf 1351106279510458380)) (node (lf 14027448521) (lf 8412679173491640680512) (lf 14027448521) (lf 14027448521)) (node (lf 16175194321) (lf 16441966624) (lf 16175194321) (lf 16175194321))) (node (node (lf 1417357) (lf 12080701492) (lf 972858889278324756) (lf 1417357)) (node (lf 11437512784544503578662) (lf 123156845821996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 14362001492) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018049) (lf 1130514568553513002) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238247673875) (lf 688139) (lf 4697915414) (lf 30238247673875)) (node (lf 105015911309487) (lf 837769591886659638) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 136354475212896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260709) (lf 76967290437640) (lf 3260709) (lf 3260709))) (node (node (lf 14966841503) (lf 819738700702728216) (lf 999906875724562464) (lf 14966841503)) (node (lf 12101460469257547055112) (lf 864793388674187322) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16712081637) (lf 1130514566540247052) (lf 16712081637) (lf 16712081637)) (node (lf 3178833) (lf 4697915400) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 837753097467133963) (lf 76968230125580) (lf 1597579)) (node (lf 4228243499) (lf 8633895976193365557292) (lf 8191327250706466537534) (lf 4228243499)) (node (lf 5704933443) (lf 8486529200181396406336) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 134704670638112) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 1080963975187660854) (lf 765693303735009300) (lf 1302663)) (node (lf 12953493657) (lf 100067638165556) (lf 12953493657) (lf 12953493657)) (node (lf 123709622395033) (lf 1080992560946430036) (lf 123709622395033) (lf 123709622395033)) (node (lf 3350935) (lf 134704670638128) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 14630838362) (lf 104458302767126) (lf 48929945346057)) (node (lf 1597507) (lf 900819986669961270) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 134699569741832) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 81366008102920) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 102264782405656) (lf 4698013732) (lf 2886000675)) (node (lf 15772377291) (lf 1026922976333430842) (lf 15772377291) (lf 15772377291)) (node (lf 131407546245323) (lf 137998641790996) (lf 131407546245323) (lf 131407546245323)) (node (lf 3277151) (lf 93461709930504) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 810742499986800684) (lf 972854491231944716) (lf 10000375941)) (node (lf 11216124835161333678096) (lf 900814489111822380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 1080973869248577608) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 16844898340) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 900825487650652224) (lf 8781532965983954173972) (lf 5436088337)) (node (lf 105016045559979) (lf 900818887158333492) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765570287405265141786) (lf 8855464093750886432854) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 1103496271069052996) (lf 3293453) (lf 3293453))) (node (node (lf 10404369013426501148682) (lf 1117019160485757030) (lf 999917870841004054) (lf 10404369013426501148682)) (node (lf 11953868501719538221060) (lf 12214501430) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8634112179769926238370) (lf 16844718088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 93461307113480) (lf 3391803) (lf 3391803))) (node (node (lf 10773348927598900822020) (lf 9150485864056349065240) (lf 4698013734) (lf 10773348927598900822020)) (node (lf 129756332376204) (lf 8634085135074296856634) (lf 129756332376204) (lf 129756332376204)) (node (lf 15906676909) (lf 16844636182) (lf 15906676909) (lf 15906676909)) (node (lf 3391851) (lf 936853181466918920) (lf 3391851) (lf 3391851)))) (node (node (node (lf 221195) (lf 1080958477629521964) (lf 909808493555531796) (lf 221195)) (node (lf 12550824099) (lf 8412679162496524402732) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568621101266) (lf 8634112164368642523208) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2040025) (lf 16442245158) (lf 2040025) (lf 2040025))) (node (node (lf 1220629) (lf 13422878792) (lf 936833390257324054) (lf 1220629)) (node (lf 12685058221) (lf 117659824472116) (lf 12685058221) (lf 12685058221)) (node (lf 12913148743045081579550) (lf 126458467762266) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326231) (lf 138004682096710) (lf 3326231) (lf 3326231))) (node (node (lf 12617728140) (lf 774702704428941336) (lf 114354578309152) (lf 12617728140)) (node (lf 98531217785703672605851654) (lf 8634085132875273601078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 138004682096648) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 2416181256) (lf 3162439) (lf 3162439))) (node (node (lf 129205167038635) (lf 117657945423896) (lf 999917870841004070) (lf 129205167038635)) (node (lf 16040730831) (lf 8043681241621995257920) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 134706147213334) (lf 131407411994831) (lf 131407411994831)) (node (lf 3391859) (lf 972888576092618760) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 117656804573195) (lf 7969660049559096819724) (lf 548899)) (node (lf 103365704237196) (lf 810742496564248620) (lf 972888576092618800) (lf 103365704237196)) (node (lf 16174948553) (lf 117660629778496) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731837136) (lf 134701583253536) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 385055) (lf 900819990092513334) (lf 81367081975828) (lf 385055)) (node (lf 16577454263) (lf 126455380754476) (lf 16577454263) (lf 16577454263)) (node (lf 66526426865737) (lf 1026943867054456916) (lf 66526426865737) (lf 66526426865737)) (node (lf 1157561459784024256) (lf 1103503965905731626) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 47832447000599) (lf 1080981567373705302) (lf 3221536790) (lf 47832447000599)) (node (lf 864796144299327646) (lf 8412553067204515938358) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332287299617) (lf 128658162139236) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 76968364179464) (lf 3227943) (lf 3227943))) (node (node (lf 35736342700049) (lf 8412535036313332006936) (lf 118753161953312) (lf 35736342700049)) (node (lf 14564335817) (lf 8633941019886220738618) (lf 14564335817) (lf 14564335817)) (node (lf 1876169) (lf 1130525561656688652) (lf 1876169) (lf 1876169)) (node (lf 3342673) (lf 122052099211272) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 963853892201398296) (lf 76970511826956) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 837764094328520748) (lf 972885277557702724) (lf 7449600047)) (node (lf 5839151123) (lf 125357211287616) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 134706147213344) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 864793392096739386) (lf 882786895388868628) (lf 1695903)) (node (lf 16711590041) (lf 8043618184630142189620) (lf 16711590041) (lf 16711590041)) (node (lf 1117015867454570648) (lf 16107044948) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3547567) (lf 138004682096688) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233353) (lf 1026943867054456843) (lf 936856480001851414) (lf 48930482233353)) (node (lf 5033746499) (lf 8633977046484216512566) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 16441851912) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 855765297221763080) (lf 3260721) (lf 3260721))) (node (node (lf 12013887651) (lf 8043645190834743672856) (lf 1071961172301299748) (lf 12013887651)) (node (lf 14027415749) (lf 1116994970223018042) (lf 14027415749) (lf 14027415749)) (node (lf 9224444023324234498250) (lf 134700107087892) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3490145) (lf 999892582073188360) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 900814492534374444) (lf 882782497476739084) (lf 1105927)) (node (lf 3959857203) (lf 109962706092076) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 8265105225299742343240) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 138002668584996) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080969472745799744) (lf 999880487445512212) (lf 1204243)) (node (lf 105015911211163) (lf 963869282075836468) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868826) (lf 9150639020528540401750) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260687) (lf 1103503967650562116) (lf 3260687) (lf 3260687))) (node (node (lf 12550627475) (lf 1117021359509012586) (lf 999883785980084250) (lf 12550627475)) (node (lf 15369576645) (lf 8486466144289054965814) (lf 15369576645) (lf 15369576645)) (node (lf 1603336999258325028) (lf 138001863180296) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 4697800712) (lf 3277119) (lf 3277119))) (node (node (lf 10846928735012479320070) (lf 1026904284635758616) (lf 107756837699622) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 8486529196882861523002) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 138001460477974) (lf 62129856929871) (lf 62129856929871)) (node (lf 3162479) (lf 107756837699592) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1269899) (lf 819754097288069172) (lf 1071938082556788756) (lf 1269899)) (node (lf 29140480991253) (lf 117659287601196) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254830153943) (lf 9150639012831959007304) (lf 135254830153943) (lf 135254830153943)) (node (lf 2105595) (lf 134704133701670) (lf 2105595) (lf 2105595))) (node (node (lf 46730922074117) (lf 123154362794068) (lf 2550398998) (lf 46730922074117)) (node (lf 35738356244535) (lf 119858847760436) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162959) (lf 131956025983066) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 1103503968053215306) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 8486276976612030644248) (lf 972870983906312224) (lf 2214846491)) (node (lf 1646665) (lf 8486529194683838267446) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 134699569938444) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293511) (lf 107756703186952) (lf 3293511) (lf 3293511))) (node (node (lf 129205167022243) (lf 8855446045267516456984) (lf 855777392386883626) (lf 129205167022243)) (node (lf 1071978771065200842) (lf 8855337980866691924032) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8855513644349823500462) (lf 137999044362266) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408249) (lf 999913472794427400) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 128651921014795) (lf 76968230043660) (lf 1204357)) (node (lf 1062952877763674252) (lf 6863008545114027376684) (lf 882809985267433534) (lf 1062952877763674252)) (node (lf 16174948497) (lf 8855419045659984740416) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 138001460477984) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 963870384875814966) (lf 765693303332323348) (lf 1187979)) (node (lf 16711606453) (lf 131952938975276) (lf 16711606453) (lf 16711606453)) (node (lf 53332287234073) (lf 15033172052) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 138001460478000) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279848181766) (lf 1026940568519524363) (lf 118753161691158) (lf 84023517546408279848181766)) (node (lf 1581121) (lf 864791189650931766) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 8855491124144743727206) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 76970511663112) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516225552) (lf 7379535382582227583000) (lf 999913472794427424) (lf 10625756967207516225552)) (node (lf 58829979607107) (lf 7896107285733515526202) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040009) (lf 137998641578004) (lf 2040009) (lf 2040009)) (node (lf 3490133) (lf 104457765699592) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 1026904284635267083) (lf 76968364376076) (lf 2483101701)) (node (lf 130854635823274) (lf 8633913990591875072044) (lf 8191327254005001420868) (lf 130854635823274)) (node (lf 14430134419) (lf 128655746220096) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 138000118136868) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 981886979388424203) (lf 1071938082557001748) (lf 1140957193)) (node (lf 2039961) (lf 864790090139303988) (lf 2039961) (lf 2039961)) (node (lf 1794139) (lf 9150566962934502342742) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1130514569895690302) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421438472) (lf 15033491552) (lf 111055641034774) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 963870381587464246) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 16844587016) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 936830091722391560) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275619) (lf 8633941001194523066392) (lf 1071964470836232228) (lf 55528894275619)) (node (lf 13624713357) (lf 8634040099078023069754) (lf 13624713357) (lf 13624713357)) (node (lf 16175177963) (lf 1130517865612050452) (lf 16175177963) (lf 16175177963)) (node (lf 3424613) (lf 111055640854536) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 981879285827190828) (lf 8191327223218675843084) (lf 581639)) (node (lf 3691405331) (lf 1026915279752036396) (lf 3691405331) (lf 3691405331)) (node (lf 65427317907527) (lf 117661166649416) (lf 65427317907527) (lf 65427317907527)) (node (lf 1117028512710705334) (lf 134706147213348) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1812127763) (lf 109960223162440) (lf 8781559987581718446100) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 1035926877187506228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 745557) (lf 9150593986731289870426) (lf 745557) (lf 745557)) (node (lf 3195157) (lf 134703730999366) (lf 3195157) (lf 3195157))) (node (node (lf 120409073868947) (lf 16107233392) (lf 3221520416) (lf 120409073868947)) (node (lf 47833655337027) (lf 8265123229802647207990) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789637) (lf 138002265882632) (lf 15369789637) (lf 15369789637)) (node (lf 3408193) (lf 122052099096584) (lf 3408193) (lf 3408193))) (node (node (lf 58827831877675) (lf 1116976278525345816) (lf 1071964470836232230) (lf 58827831877675)) (node (lf 5302214727) (lf 8855473085556978401338) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833871) (lf 16844898326) (lf 61030076833871) (lf 61030076833871)) (node (lf 3342703) (lf 999906875724562440) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9887652990688889487364) (lf 98961684070411) (lf 81366276636692) (lf 9887652990688889487364)) (node (lf 169328347742228) (lf 8855419034664868462636) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106603593) (lf 136352864600136) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 134705073340454) (lf 2105581) (lf 2105581))) (node (node (lf 10182981044251920580612) (lf 128651921014868) (lf 4697882646) (lf 10182981044251920580612)) (node (lf 35738356211743) (lf 8855446060660679245876) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708973774) (lf 9150612004428334268512) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 1103500669920936016) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 94568200896536) (lf 118753161773088) (lf 2080595991)) (node (lf 48933703852103) (lf 8634112154473037873206) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023753) (lf 1130496974353940492) (lf 15504023753) (lf 15504023753)) (node (lf 3457353) (lf 118753161641992) (lf 3457353) (lf 3457353))) (node (node (lf 8633913990596238000266) (lf 8634103130781108699160) (lf 972870983906541610) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 1008911876090396736) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1130507970409906202) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 666609712141336588) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 6272559594774731063308) (lf 548869)) (node (lf 24741897609229) (lf 126454038577176) (lf 936856480001851440) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 1116998268757901376) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194349) (lf 1130522264061280282) (lf 16175194349) (lf 16175194349))) (node (node (lf 11611021453) (lf 1035926879402246196) (lf 81368558338068) (lf 11611021453)) (node (lf 30239992635415) (lf 8634085127377715462188) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 1053959967663112276) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058959936815292) (lf 1130507971483648042) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12147957909) (lf 136348502523988) (lf 93461307228182) (lf 12147957909)) (node (lf 106115691405495) (lf 9150666023434607001652) (lf 106115691405495) (lf 106115691405495)) (node (lf 1004422578034032798) (lf 128657893703776) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178789) (lf 1103512765488545886) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 8633886957998994522136) (lf 909834881834975264) (lf 6375858207)) (node (lf 48933166948361) (lf 131953610063926) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 134699570216972) (lf 16711999689) (lf 16711999689)) (node (lf 3260747) (lf 3221520392) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335431) (lf 810731504870522904) (lf 972854491231731724) (lf 1335431)) (node (lf 4228259887) (lf 8264961094718503436332) (lf 999903577189695550) (lf 4228259887)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 138002265882656) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 1026920777309929483) (lf 936830091722539028) (lf 1302667)) (node (lf 2039991) (lf 8264961099116549947444) (lf 2039991) (lf 2039991)) (node (lf 123709622509721) (lf 15301640276) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293443) (lf 138002265882672) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 1080983764853276683) (lf 4698013718) (lf 48929945346069)) (node (lf 12953575613) (lf 8633941017687197483062) (lf 12953575613) (lf 12953575613)) (node (lf 140752589668560) (lf 131957099724906) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 1071933684510195720) (lf 3391789) (lf 3391789))) (node (node (lf 2885984291) (lf 8486340027006813945880) (lf 118753161691172) (lf 2885984291)) (node (lf 15772278987) (lf 963872580610719802) (lf 15772278987) (lf 15772278987)) (node (lf 1630363545429098570) (lf 137998641709076) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359067) (lf 118753161691144) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 1116976279532273688) (lf 972854491231862796) (lf 2483200005)) (node (lf 11215908654132681342992) (lf 8043645201829859950636) (lf 8191327257303536304202) (lf 11215908654132681342992)) (node (lf 5704933397) (lf 1008916274136907848) (lf 5704933397) (lf 5704933397)) (node (lf 8121147495) (lf 134703328296996) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 12482723847) (lf 7674728321559367811092) (lf 3288473609)) (node (lf 1414164371814629402) (lf 8486367063997741006900) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107521051) (lf 123159664394326) (lf 6107521051) (lf 6107521051)) (node (lf 3195149) (lf 1130534361105285182) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 15301640203) (lf 972888576092618774) (lf 50031738707987)) (node (lf 55531042021443) (lf 1053942375477051446) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 134701583253512) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 2147663880) (lf 3359031) (lf 3359031))) (node (node (lf 10773132750418740527108) (lf 8043681219631762702360) (lf 999913472794427428) (lf 10773132750418740527108)) (node (lf 15906414733) (lf 119859250413626) (lf 15906414733) (lf 15906414733)) (node (lf 1974509) (lf 16441966614) (lf 1974509) (lf 1974509)) (node (lf 3424615) (lf 882809985133166600) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740205138888510980100) (lf 1053936879865249836) (lf 81367081861140) (lf 9740205138888510980100)) (node (lf 12550856883) (lf 11543412780) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 8634103157169387765832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25233924184) (lf 134702925594662) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161191059) (lf 1080973870792310856) (lf 84664543035414) (lf 14161191059)) (node (lf 12953559221) (lf 8043744285419708792884) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 9150612001129799385178) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 134705073340486) (lf 3227927) (lf 3227927))) (node (node (lf 12684796045) (lf 6715389545532692463640) (lf 3221536800) (lf 12684796045)) (node (lf 56630687883331) (lf 119858981978166) (lf 56630687883331) (lf 56630687883331)) (node (lf 56631493189671) (lf 134705073340424) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 84667093172232) (lf 3178821) (lf 3178821))) (node (node (lf 102816082665643) (lf 8634040080386325397528) (lf 130849266253862) (lf 102816082665643)) (node (lf 7449862223) (lf 136351925076026) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 138003205521430) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3482023) (lf 122052099489800) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 105562176487435) (lf 666609715362562060) (lf 548875)) (node (lf 1351104630041640972) (lf 131951596797976) (lf 114354578571312) (lf 1351104630041640972)) (node (lf 15101206735) (lf 8486466149786613104704) (lf 15101206735) (lf 15101206735)) (node (lf 141303419363537) (lf 16844619808) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 253969) (lf 12080021515) (lf 999880487445200916) (lf 253969)) (node (lf 11437512784544503578646) (lf 8634103141776224976940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 1026940568519524436) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248952545) (lf 1103496269324222506) (lf 17248952545) (lf 17248952545))) (node (node (lf 47830433718291) (lf 981902375571374166) (lf 114354578292758) (lf 47830433718291)) (node (lf 105015911309471) (lf 7896044233139708969014) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 8634112179761805312100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 693631310173929480) (lf 3309861) (lf 3309861))) (node (node (lf 122058542669978) (lf 7896026202248525037592) (lf 1071964470836232224) (lf 122058542669978)) (node (lf 12101460473106039095304) (lf 8265006138411358617658) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175112393) (lf 1103496267310956556) (lf 16175112393) (lf 16175112393)) (node (lf 3211601) (lf 111055640756232) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 864774695634010123) (lf 76968364343308) (lf 1335443)) (node (lf 7449468971) (lf 8855256905078282829868) (lf 8781623061066245931070) (lf 7449468971)) (node (lf 5704933395) (lf 8634103152771341254720) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 138003205521440) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 7231889370199221420052) (lf 1433735)) (node (lf 16711688373) (lf 7084387492795500675124) (lf 16711688373) (lf 16711688373)) (node (lf 136904298930329) (lf 1117021358502264916) (lf 136904298930329) (lf 136904298930329)) (node (lf 3449251) (lf 134705073340464) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 14630469643) (lf 972881979022753814) (lf 18143619751945)) (node (lf 4765294659) (lf 8265042165009354391606) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 137998104625160) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 81366276538376) (lf 3178801) (lf 3178801))) (node (node (lf 3422871587) (lf 7379562404179991855128) (lf 118753161773092) (lf 3422871587)) (node (lf 129207314800843) (lf 1035930175722389562) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900137643) (lf 1103486372243030036) (lf 130307900137643) (lf 130307900137643)) (node (lf 3318163) (lf 882798990016725000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 999876089398820876) (lf 13221601413)) (node (lf 11216124835161333661712) (lf 7896107278036934131756) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704818709) (lf 1117002666804412488) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 134703730999332) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 105562176651328) (lf 909808493555925012) (lf 5436219409)) (node (lf 105016045559963) (lf 7896107282434980642868) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 125358687682646) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 1130517868833275972) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 15436144742) (lf 1071975465952673814) (lf 85232590957989897410068490)) (node (lf 11953940559313576148996) (lf 8043744286519220420662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 134702925594632) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 3221405704) (lf 3440955) (lf 3440955))) (node (node (lf 30239724199971) (lf 109961363914776) (lf 118753161773094) (lf 30239724199971)) (node (lf 129755929673868) (lf 8855446063959214129210) (lf 129755929673868) (lf 129755929673868)) (node (lf 1941677) (lf 138000118136854) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 972881979022753800) (lf 3441003) (lf 3441003)))) (node (node (node (lf 352267) (lf 1116987274648551468) (lf 936830091722407956) (lf 352267)) (node (lf 12550824083) (lf 8634040091381441675308) (lf 12550824083) (lf 12550824083)) (node (lf 122060287959250) (lf 8855473093253559795784) (lf 122060287959250) (lf 122060287959250)) (node (lf 2056427) (lf 16844898342) (lf 2056427) (lf 2056427))) (node (node (lf 46730922074131) (lf 13422362635) (lf 972862187813158934) (lf 46730922074131)) (node (lf 1548469) (lf 8634058110177997701172) (lf 1548469) (lf 1548469)) (node (lf 123710025195735) (lf 8855491117547673960538) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490073) (lf 1103496271471706186) (lf 3490073) (lf 3490073))) (node (node (lf 103364428988556) (lf 7895981166252251250712) (lf 118753161691168) (lf 103364428988556)) (node (lf 98531217821732469624815622) (lf 8855446061760190873654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427854647335) (lf 134699569823756) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211591) (lf 2550398984) (lf 3211591) (lf 3211591))) (node (node (lf 102816082649251) (lf 8412697165899917639704) (lf 1071975465952673830) (lf 102816082649251)) (node (lf 14966972619) (lf 8265042170506912530496) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 138004682096662) (lf 131407411994799) (lf 131407411994799)) (node (lf 3424627) (lf 999910174259494920) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362793995) (lf 8191020978444014092300) (lf 77978150488493595035746308)) (node (lf 129754989961386) (lf 7896017206044386557996) (lf 972891874627551280) (lf 129754989961386)) (node (lf 14027399313) (lf 8265123235300205346880) (lf 14027399313) (lf 14027399313)) (node (lf 974947) (lf 138000118136864) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 100061195714567) (lf 81368558370836) (lf 647199)) (node (lf 135252682399922) (lf 9150638997438796218412) (lf 135252682399922) (lf 135252682399922)) (node (lf 48933972287513) (lf 1053965465221333076) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 1130525563669954602) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 1117010364392734806) (lf 107756703236118) (lf 47832447049751)) (node (lf 864796144299262110) (lf 8855274924974350483510) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944728738332016672) (lf 9150666049822886068324) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260711) (lf 765688905285599240) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 8855256894083166552088) (lf 122052099489824) (lf 53330676293657)) (node (lf 118761216090308) (lf 8855301948771138011194) (lf 118761216090308) (lf 118761216090308)) (node (lf 16712081609) (lf 1103512759985618956) (lf 16712081609) (lf 16712081609)) (node (lf 3277139) (lf 130849265975304) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 981868290710913048) (lf 909804095509102604) (lf 1089541)) (node (lf 12819226795) (lf 7896044227642150830124) (lf 1071964470836248644) (lf 12819226795)) (node (lf 102157552558725185994768402) (lf 8634112159970596012096) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056371) (lf 138004682096672) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 900822189115768890) (lf 81368558469140) (lf 1695919)) (node (lf 1581209) (lf 8264979113515059462196) (lf 1581209) (lf 1581209)) (node (lf 1117012018962432152) (lf 16643981396) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3383707) (lf 1130511271360757822) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421454868) (lf 1035951068658057312) (lf 972885277557686294) (lf 10330573015638421454868)) (node (lf 5570617411) (lf 8855337975369133785142) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 16844505096) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 882786895388639240) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 8265006119719660945432) (lf 107756837699620) (lf 15235113123)) (node (lf 15906513099) (lf 12482936890) (lf 15906513099) (lf 15906513099)) (node (lf 9224444023324234498218) (lf 137998641971220) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3514795) (lf 104457765781512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 94567060373548) (lf 7969876222341210996748) (lf 73735)) (node (lf 3557187603) (lf 963864884029325356) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 8412679177889687191624) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 134704670638116) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1071938082557181972) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 981883680853753908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 128657222615126) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 1130525565414785092) (lf 3293455) (lf 3293455))) (node (node (lf 14698111123) (lf 15704580202) (lf 84667093254170) (lf 14698111123)) (node (lf 13490495621) (lf 8855401025763917086774) (lf 13490495621) (lf 13490495621)) (node (lf 1603336999258325028) (lf 16442245128) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 111055640641544) (lf 3309887) (lf 3309887))) (node (node (lf 10847144907794593103878) (lf 1035911484024717336) (lf 936856480001851430) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 8634103149472806371386) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929839) (lf 134703328296982) (lf 62129856929839) (lf 62129856929839)) (node (lf 3244399) (lf 909834881834975240) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1400971) (lf 864790093561856052) (lf 693635711173345300) (lf 1400971)) (node (lf 169328347856932) (lf 8265123224305089069100) (lf 169328347856932) (lf 169328347856932)) (node (lf 135254830145746) (lf 128656283091016) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056429) (lf 138002668584998) (lf 2056429) (lf 2056429))) (node (node (lf 46732801155093) (lf 125353386082388) (lf 3221487638) (lf 46732801155093)) (node (lf 35738356244527) (lf 8412724202890844700724) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162911) (lf 136354072559706) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277083) (lf 1130525565817438282) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 8633850929201975492632) (lf 107756703318048) (lf 2214846487)) (node (lf 44535120453701) (lf 8634103147273783115830) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 137998104821772) (lf 16040911075) (lf 16040911075)) (node (lf 3342663) (lf 4697882632) (lf 3342663) (lf 3342663))) (node (node (lf 6862972516324592599178) (lf 9150593950447406153752) (lf 7969849217236121141290) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 1080995317913600174) (lf 1130496975293464602) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3424633) (lf 1071971067906097160) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 76968364261388) (lf 1335429)) (node (lf 129754989961356) (lf 7379517379178834346028) (lf 7674728344649111994430) (lf 129754989961356)) (node (lf 132506252353737) (lf 119859653066816) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 134703328296992) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 981884783385329718) (lf 81367081992212) (lf 1187975)) (node (lf 1581239) (lf 136350985551916) (lf 1581239) (lf 1581239)) (node (lf 66526963769369) (lf 1035953265466703956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 134703328297008) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 1035947770123173978) (lf 122052099227670) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 7896071254737473241142) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441489) (lf 9150666050922397696102) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195179) (lf 909804095508938760) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972919787536) (lf 837753099212242968) (lf 999917870841004064) (lf 87046201075363972919787536)) (node (lf 12175256455500754599946) (lf 8043681238323460374586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664420122824) (lf 134700106776596) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3539285) (lf 107756703236104) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 1035911486239457304) (lf 972854491231846412) (lf 4630585349)) (node (lf 62126769446959) (lf 8855274919476792344620) (lf 8781623064364780814404) (lf 62126769446959)) (node (lf 14698569923) (lf 131954281152576) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 16442064932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 1026922976333217803) (lf 855765297758978068) (lf 2214731789)) (node (lf 1116998272919437464) (lf 7896071253637961613364) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6376087627) (lf 119861129461846) (lf 6376087627) (lf 6376087627)) (node (lf 3260681) (lf 1103496270666399806) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 1053967664244621323) (lf 114354578571286) (lf 14563877013)) (node (lf 15235326147) (lf 981884780365381686) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 16441966600) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 972858889278226440) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338053) (lf 8855301930079440338968) (lf 114354578571300) (lf 29140078338053)) (node (lf 15906463885) (lf 8855401027962940342330) (lf 15906463885) (lf 15906463885)) (node (lf 15906726117) (lf 1130534358286712852) (lf 15906726117) (lf 15906726117)) (node (lf 3457381) (lf 114354578391048) (lf 3457381) (lf 3457381)))) (node (node (node (lf 40133852209157) (lf 981879282806915083) (lf 81366008119316) (lf 40133852209157)) (node (lf 3959840787) (lf 1035922479140995116) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 138004682096676) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 963880280480464968) (lf 7969930269934786052116) (lf 3422740499)) (node (lf 12953559227) (lf 1053941275965423668) (lf 12953559227) (lf 12953559227)) (node (lf 794709) (lf 123159932829786) (lf 794709) (lf 794709)) (node (lf 3227925) (lf 138002265882694) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539877081226) (lf 16107044875) (lf 107756703219744) (lf 8043618172539877081226)) (node (lf 56629748359235) (lf 8486484158687564480566) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676933) (lf 134704133701640) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 130849265860616) (lf 3440961) (lf 3440961))) (node (node (lf 58827831894059) (lf 10201235480) (lf 111055641034790) (lf 58827831894059)) (node (lf 6375989323) (lf 126456320278586) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 138002265882646) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375473) (lf 1071964470836232200) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1206973497100812292) (lf 963869285364187188) (lf 81366410854420) (lf 1206973497100812292)) (node (lf 12148170901) (lf 9150566939844758159404) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882133) (lf 981902372551442516) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105533) (lf 138003608223782) (lf 2105533) (lf 2105533))) (node (node (lf 10182981059645083369476) (lf 128649974677515) (lf 114354578259990) (lf 10182981059645083369476)) (node (lf 34638576148527) (lf 123157382692916) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265145767599913156766) (lf 125359358771296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 1130525566220091472) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 6715425574329711493144) (lf 104458302767136) (lf 4228112411)) (node (lf 44535120453641) (lf 8855473083357955145782) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 134699570036748) (lf 1892581) (lf 1892581)) (node (lf 3490121) (lf 122052099178504) (lf 3490121) (lf 3490121))) (node (node (lf 8633913991695749628042) (lf 8855464059666025971736) (lf 104458302767152) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 1026926274868314176) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 1130511268944838682) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539321) (lf 5682263784414951669772) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p36624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30499953359b0219dc33a86730ce218547718cf517ca033c999c14525cd4cc66fa856d1c014b2631092c90f714cbe037805b035a4c140f18713265b200c38f52f3a5e61c52995c05b26094ca60ba809b00fe4c9e36788010d894c963398bdea64700e4354806703ae1ae400a86990eda0db2990c0cb018e34f298fc3e107ca3b7a976c7770d5b026c35686d88d531c4438c86990d521ae43ba92eca63b1a8498dc6d301354c6697482290ce619c49758df71d163a446a483e50bfe33ac5ee8145262f026c36786d30d321a8435c877125db4bb403353158fe21dc2989c7190f5e1dd268ec6730cde34745ee81dd04914c4603782290ce619c4337931107b617fc68e8ceb17ba0774124872f0d321b3c388809b260a05146fa53118ce239dc771930507ca1c64354877506da0dc419a84531de20fbc283530f83ae4c2e0d181fea60b06b40eb5303866a117c1b94d81833a4c1c73282331b0205cc0c48dfb00da4c0a6c0cd8100e639940ce930f260a4c2a987c6730cde01b40378dfb1d0a4ac411b930d805e07fa985d30704664c0a984c05b0ce619bc0ea92b703463a1411b81fe9b0306749838e650466016c96b8d81257201ac742930926164c1404d530b835a08cc02d86d30d421c540eb856d1d454c266c080bf1c354c1e1f28ea2a60b374c0bb8e1aa607386c7208d4d256a374a980c06300060462977d2ef01354bfe03e824725fb1b1c97dc8030e614be697a809aa5e34bc404d52f78fe21b9a97ac6e725e71fc436952f18daa49ec08c52ef8dae092c39bc6a90e6d4bb6003836ca5d701b40378df6a5d3033c0638d60a5b737dc0be8dcea5ab200437152cb80b24b2a95ac059007a03140948e4980c61d2604d87490d711bde3ec86f68d6f39246a0837b1c99067695a8eb51cbe3a0c0d292db00e6067410086790cee19cc3378217046e07fc01792c71c1601b435b92e7019638da35bc673046e19bc96d807303fe009c96a83d30d6e02e40c68f08a5cf089402d867301361f94369831d0d420c4c38a828503a94b9695b831d050a0c4a18ac3150e214b8e123927f03a94b864008710a5bf19cc96ec31b053e0c5a96dd2d703394b6640186f2a5af19e433b821ea5ab067433c8677043e021c0ce52d390021db23c3c3d700ba060404d86cf0da61a64350878d0ee2100c271836a8d4b200c368400982961bcc37b869d0d4a1b443c3809b00120e7a968c6f70fb21e1a967c6fb03354b3604d87490df5067675a92b91d3206741018e5ea597037404d86cf0da21b4c34c869d0d421bec37986e70336052c271811aa58f06249584d6d819635b402d81990df61bfc34c86a10d9e1c4435e809b03ae01a41b18eeca5871ba4959c7d90e2d496e08c80630d5f1b8c18ac8010d71077e40186dc833b19c454092b525723a6403786730cde21c45208a9903be4b0c18a831d258e02dc0ce43158ce64ae474c92c3062619bc54c8a41256a1abc18a8def25660a9c14c82a508622a7c50d897d0c92496412a925b0fe64b2640387eaa58718d4315818d1e1237bc9618eeca58f0c7495c8e990ce629043378a9903be21c495a806f1d6a4b1c0c68f091c6e1adc06587e4a58f19cc962c29f06354b0e23b845f14e94ae6339866f00ee4ae2960c07300ea05b26cccf0107723662959d2c101aa0374959419d833a3ad2960c0590ce60c4c18b82850442047c74192bf8dd606b40ea92bd8d521c623e6c8050f994aee38c809b0d521b5a95cc23703f54ade0d681d4a56b38dc6b6c1771bdd06760ce8e368fcb091c3e2c09b0e5e1d2640086ce833b19c406582470e5e1cd434c86a50d9e1c0404d86b71e12140c284819c8d6f0f8c77646af8b261aba358c6b10fc91abe54f86af0c8e35b2357c6af0b222a72357c74908f219843fb86af0fc61fcc35b85950c021f146b6c57f15291f163e28a550cde2a6429a857106fe35b23a4c5930e922a7a959ce0b256319cc33892af80ea057a3a4cdef1e0a19bc31a862b15321d2452a857d152a14d432386630fe61adc3e2857108b211cc53a47499e0a125453343158ce229e426e8a5c86270c5405983128d6b1ad43a45293a5261d2a956c2eb25111ace35987fca55702141e852a98c8e1982946d28d0e954a9e12a92a58cca4a8e13c92a18fea1cf6402873ca53f1fdc357875f06414a761778686a537193494cc36508c51d6e35b875aa52f1adc3ad8322a52b0c8c147875b0e8f201c3a35293900e1cea948c25304f14a3e08a828e8fdf1fbc31046ef8d661bba3d3c8070f4d4a3640387f28f43201c3d0528b8ce60b6416d826d03f11cfe3fc873e8c0f181c3435289810a05b2943c6330c4a498a942c23703ed4a0e122819506494a062e083ad079149fe38888010e5d0b7633982e305b949f633982dca4f71f643745279815602c401a527787e602e293ac0e7088549ce1ea84068f5320043d4527187d61092937c66f0ce62f8a936c40324d71db423ac8010f1911be23a862f08dd49a628e86868a0335742658d6889fb140405a84fca4cf0bc434352658c6a189c931c2eb0d0d4986331855324bf1fd43ddc8050f754976045867f0cfa106c1e8805102e1496e2978620a4b319242468664998b496464c847f1989496624284911911495e3258664a4ab17542eb809aa4a70904302525184b20bd4162524f8482082a926c3650715) (ReplayFast.packedGroup 6 0x4d761f39360a6874d6c6ea8e1d02ee016474e886b0cf219c4337867302be00c4071817126ba3a1c9a1935f1d8e4d841e983e107663af29b0c22300de032c04d86d110061c7c0f181ad1cd14d7e70e8dd50c5619d4337863526460fb41f98ec11d8a149c75d84770a1e117c66153439d3a3a1c111806f019619bc05b823d1cd24cbc0d6856303c617c438f85fd26854d760469352a6b719e433a935d26b618dc3158296a6bb18dc315829726ab0c74937d35524dd4d6e19593598cde19cc9aa8b94a6af4b6c33c867506564d5a435c6790cee19bc03b8073043621aa9abcdf125b637ec6fe866f063e30f29aac66f26aa0bd461e53558cde2e0a3adc3210eb61d2a4c3c98724dd4d469508276a69f0cac5ca534b883218529a3c5fd0be5261e4c393470cde4b7c9a581891be2370469c81291415261e4c3934ea69b095413b4987a6a2261c142934d04024d4c7438e4504063a729a9c0750cde19cc9a9534d8ce64d1c95cc1890635261e12c828526a24d343a588070e76080433786731bfa4ae41898df71b8237c49a582ab1bf634e4101812904ee261a9a9c1fd03f600bc05992b0a69b4d349a8c2f30cde4d4417a8c3d0cf219d4195535185e64d3e31b862b0cde0a5c5c1534d8cde0b1c12c825517060a645825349807200ec6c181611b614d1e11d856aa68319bc11d83ed267f18342fb533d8dba200c35d53339bee169470145018a0234e2991c66f1c994c7611182251cc14bbe1f98502a5d30cd400b52e787c639ba972c0e3258d4b7633992dca5b74b6c2b552dd86360a8418b52db847619bc96f80b51c9b17ec2c285f69c7b19bc2f985fb0bfa0f4c9774e0fa69237040ba8dc48e3b200438e4dd980ee08dc339866f03f607fc10081a325cd36166c4803900fd360697992b69aef1fc438a4d559b9e36a46a48d41824a046268fc6ff1a3b1fc435e4c6f80b64d024a4c5a51ce51f5e09481988d6f016404d92f5023d1a66338845308be141c73f456b8ad638f4739819d1b021a64730806f1cde0f946e68229267a384a34ec8070e951a6603c86730ce219bc11b81ff00660ecc05a92dc8ad7016c71e819d1b0208a433b86750c6618ac2bd869d0ad639447268d4112920f942b686990c2a39542ff837f18de1aa42ca859d03ae07646888d1f03620a2c93046999a82393402d83b9076a35dc35b93228ad706746c08e3d0d3a016c11481a50ad6357499d80c7007a075c38886990d72018c0948e268ad706940ce8d811c7a1a749a5856b0cee19d4338866f00f21f5c2b685d31ab2347430a83f707d236241d9806b041200c499992c72661347668e8a0e8faf36044a481a50c5618cc2bd805b033a08a40eb87110d321ae43eb8d59007a018c68ec1291c452df619d83d09293031c06092e9077234ba3ebc19d07ca1c4434c872f0d8a36043eb894907720ed46978d5500d608240228080929306746c082290cee19d430a8d610bfe092468e8201257235223ebc7110d321b1435c803d0d52018c1bf837b025238ac1dc83b51b0a1a86035820901011a7602d82291bbe372469b8ddd034a031c1f2856d03ae1aa41bf837b1bc60ed46ec456b9b0238f434e856b033a19cc3378b7d0d423a347398077046e07ec0ff83170402068c7138173031a06240658ef71c060f9c03692e68d4301643398313050a067411486710cde18cc31580790af6383c05b823707663984745803107ca15b49638c371292076496d87150d421b4c3eb809b048a1782707c66f0ce201e433986350c560c5c05a818d076611dc01981ff1c1e39825bec6730ce219bc6ef8dcf00f208dc0ff8317006602d41d9469d9c7a19cc338866f0ad61a746ef8dcf00f24b9234ec56b1c7a36040ce86730ce219bc319862b0d3a01e42bd8b7d1cc24b9611b81ff00660ecc14f80b506352df6337867100f20164114934b053e4b9405b823707663a2c70b8031065a0f942b680cb02ee4b1c5be8a05022a0dcc3b892eb26394b96337867100f219cc31a862b063602d40c683b308ee00cc0ff8e0f9d163a5c2b6845f19a11a76339866f1d1a39cc03b823703f607fc100802f0346389c963829f019605dc701831b00da063497383e71ded15ae037819d1b0208a42b58dcd1c264cf41f28e6e8ad73604990806f033a08a434e82031b92383c0bb8e4d07ca15aa71ecd812642067471e85a5268e4cfc1f080711b0208a42b581770d3a080c707469d835a016c33981e30e3a1c7c34c869d0e5e1c4c9728246a69719cc15b82a5062515ae0d6805b045219cc33792e70136080c36986a10e2a4c1495b856b050a0a1c18982b905562c14694827725af4a843314e3da68e06741f080711b0208a496b92b91c2e35240bb92b51c794b5e33c8677042e4b5c0398201268e4cfc0ce83e100e23604339866f046e07fc01781a3258e4d2499092e6a69305dc0be8df0a68f4cfc0ce83e100e23604339866f268e373c03b823703f607fc100802f0346371496380cb1b8205d497353478cf219dc33781db0b4a372410b820315314d1638f9343a5f609229a0c03b00c54cfe99f8e12a5474a8c331533f833a36046e683e100e208a499ec1771a8a4ad471d533b9ce615b476f5339a5fa020299bc8030d8d1f163e28248a66b080c7284d899dc60ee46c45333833a15b46c086730ce217742e9933507724b5c6c48a811482)) (q (ReplayFast.packedGroup 6 0x200436b872f26fa0cac12693590bfa49542fb8dee85ff08c40b980b3014e19bc33986cd0e221c5440087f10e5e1d4c18182c31b9e07ec10082471ba5063e17f8e13031e379a3aac7550135386e70d81d89bcf379c17f8e1c9c3749fc1264de785fe379c7099301016a02cc05380570cde19cc70d80c7256638dc2fd85f70ac617f412687330fe21c540eb930524b54ace2e8856a9bcf0bfc3638de726d64acc6f8536b831a3872959c2ff1bce38cc18e92b31c391fb640287ed0c414ace70982ff0ce60c4c14292b32603089470d52b380ae03749598e27099601b40b993010e321ebc37c814aa56705cc05a80b3014e19c433786730766388c019845f03fe047c70b86e904564acc95b4de79c260bfc0c7c6c705e637c46f3818ea6cb01f49add35b0e31379e144823102e6015c9b28de7270a4daa9b2c0dd00da05cc02b86711c464d94715851909fa114c08f93858dd21f6438b9300a6cb05cc02b80c907ae026c36987f10e2a4c02709c2ff1c254d86338867327060bd45e34d6d8ce2307a39ac12926c90bfe17f818d26c21cd405a80b30cde15ac2fd85f71cfe18ac33a86352682160c73b85271cde11dc287845f06fe315239ac18d0252031402b93850dfe1c043f887d90d7a1b9c38a86d50e6a018c094817300ae000c08d81291ada3ac422f8ea29adb001400080c502e602d405980570cde0894126809b03ae17f42ec85f71ad94e1609480c502e6066275bc05727090bfe9b081290d8e0bfc9c58eb71bf94e2e0b982ff271604a406282310dd54e2e17f86c726c204a46fa8eb781ba4d9217fc6c7031e3adc17f8e68a70f347439942ff8d8e37d49b08129018a05cc05980a700ae19bc3398199270e1c0417f82c30fb2398439a81fb0402091c732538781ba01b49c581489d6f19e433a832b1d6d4d8618e9361270e3ade3638673050a0c4c1448dfd01ba063c09480c502e6015c3388eb703361bfc3f886bd0dce4e3c08d845309fa4e4476085191d86116475d539186fe3aea75bc6790d8e05b4339828506260a246fe80dd031e04a40b980570ce2142427e845302361b8c40086b9271e3aec1bd837f1d6e0f0c760538f825203149c6c05700d14e2e33886f50de61fc440186e70dfa046c0cd938988a6142427e5387863a19cc9b08285062604a406286c702e6015c33c8df51cd201b406e82f5135a05ac0a4813f0dea1bcc5db8e7b0fe2200c37386fd023611ec0cd5385807a018a9c0c03900f94dfe09480c5044a1baa9b9c5630bf54d869b08057025205cc9b9936b0dc6200435c8129018a05cc02b86eb00c6089401e8e40a6e704a406286c702e61bac1128dfaa6c319e4363816d025203140b980571bea01b406e936b0dc61ba437388010fb21fc435c86d50dea05240a593611ce60ee41de8e6f1cee39ac1bf803f00c94d8603681730c6e18ac2658e7f031a0a5c734935505ee0e6c04d52e780ae39226d0c22d04463a72363c6c7031639fc363818902e602d405980a700ae19c4337867326e639a470992e71b4239849a981ff040200cc1d98e7300e2399418f82270fc936863638d7b25ce36847098129031239a49b9817300ae01bc1168e489af700e401d8d7b02c2369a9a4c2351d314c2e18f824c9b431b1c6e648938a1e1022366c0b3014e19bc33992b703aa4c2c6e746c783121b346ea82311b8a031436386370c560a5c0a1886b00ae19e433a832b1ba60c7c449937e8d9b1b346b9c0c52642386a366c6c7031605cc02b934904621bac9b081291b4238cc0b08d7300d64c0438c87af0d994c0605980a70cde19cc95b81d524b74c2c70b46eb80ae1bac3d7871903aa0044002925a8dd7015c36086eb26014bce97981d8a6931b1c0c486370c560a5c0c580570ce24d2470e8ec5018a04a403186bf0fb24e045b353838ce22d9a9c0c7010dd205cc02b8129023a138c0cd47558daa1f643aa46c78d8e050c435818900ae19e433a8dc51baa0314118832b26fa0c7c46d937f9b8a06246ea831f031637ac6c281730ce61f9410093531b9e07745cc4d8587c63772363c18900ae0a249a48e1d018a04a403186b90d76200440186cf0dc61b1c6c282251d3936160c48e1d0252062c762817300ae36146d880d70236117c75d4d8583123874062818b1d8a05cc02b81611b0601ac04d83df07b20f8c6c28ebca6fb3a741448dd2a6f74bdc37a46a5802e026c352869a8e4b1ebc39253799c160b0c74c476b8fe21daa9bbc7590eed4c9e993809aa6eb1b4404d447588ea100a99ec09b081211d623a86ce81f700ec02b80c500ca4cf407d5373818a384a9b8ce8505863a729b7d35706494d8609293609c5f347c0cc4de79c5e379a9b6cd1d0d914dae06e8118a6d30b0c0f0536780de0782366c6d70d9a026c1ec83df07c63614713474d900a1d329b2c057018a05dc0cc811926c74bdc37f5361825e37129aec72526b71ebc36653578fee1d7a356c6ad0f294a5e3d786a69c5f38bc6e281351a6d38be096812b1a79379e6f38e2f02523592359c6b30f391d2e94b874a8fef1fe43fb53438dae026a3ccc8050f31261e12a827890d719c43378673130e4b6c435935726b63a746ea80591c3a05dc9a180b3016a062c762935d1d0e07fc0198e69076639141128ebd00e20f7c95a8d50a6bb032c337806f04464d7476385f70bfa1f149afc3e31d75) (q (ReplayFast.packedGroup 6 0x38ce1dc816c8f0f19c40c783ef0a0e114c03c866f07660cec19682f300ae1e1c9cc86c701361b3c36988010fe21ae43b8931f1c664edc7374e3380ae0dac1b9837b0ada39aa3c3c671031e0fbc281850900f219bc1d9833b065a015c7458e891c660dec3b6877110021fc43c686d30806026c74882210f0e4cf239ac1471d2649fc39a4e33831e015c33885070a06114c1b5838106fe38ca39ac735028e4eb49da93b9898e3b7a9dbc0770da61fc438a86cf10021cbc11a80570cde19cc7518e23040207f40d181d505123772711c235048e0c7c71153b5846a01b40bf805701361b4c3f88715275e39cc99d81d90512377a9d7c06d00ae026c36987f10ee2063c3388335275e4ec405b85070a06114c1b5838106fe4ece73d85191ced4ec603b86d110061a6c36788010e0e1ae403680570cde19cc0fd81ff0402007c01781a31c7600f400b8063038e036409082730216369a9d7c33500ee015c04d86d30fe21dc40c786710cde19cc2b6837308a6141c05b81ff0346384a959c05725654eb611a806d02fe015c04d86d30fe21dc47468e611d16063c02b8671066a15b41b9939108a63a441f585068e6b051c74982f30c6e18ac77d8e83275a0e6c14b8def26aa037414487351c6d4eb617986c702fe01b402b809b0d9e200435c8eed1cbf063c3388e5f07020dfc7828f0107d614642814e5f80ae019c01e8e5e9d274e949d48e92a7570a2437553a9a74e3b7c74583d5267e3b8a9d3c3dd07ae3a3499f8ef0a74b089c1188e649d270fcc0bf806d00ae19bc04d86d30fe21dc438a8e931d164e76987823926e54c3e02b866f0ce639bc745807704724c3a749c671031e0fcc28384530a06015c3378de7066a0dcc1b5856307020dfc2fd82391c673a4428c8e929bcf3a3499f8e508daf0374260c2890d6d051e0a384c1273a3ba436b8de71c663c2473f822f07ca01b402b81ad256715b47094de7817a03246f34ed78cea19dc33983f70bfe18545f246d7828e1304784939d1dd20f940368e971cfe08cc2b692b30dae3b140bf8ed6a56713040638eb09daf3b5c9598ee89daf3ba41bd837f1dae0ed477f46d780da063c02b866f0ce601dc11b8e7f03fe0c6c11981a3050a075438c87af0dae026c719c1751c654e8e1bf93a10ba610129d0c37f00ae0dc427184029d8f0674763531f80ae3bb498f8edaa73f015c95b414780da063c02b86710cde051c260939d00f20fc49cc83b31dd23a5c196833b1dae00fc1bd939f1dfe0ee46ca80bd0f0e08847588e7f040a06b40f080671a3a1c823c3c07907e219c433783b300521e1c2fb539f80da015c06483d7273e088411d8ec502fe4df29cfc3d7019219bc2fb85fb0bfa158c202926b27354e7626084c71ded4e461ea8057066a4e429cdc05727230dfc1b6538ba56e1c4435492e99002158c397935f0be5396e02b8e7f04624dac72d4d838ce219bc9c5478780f24e720a3c145028e1e1c6c180af04764ba47624d839bd6063c3398d831d8a0c6c18b8285063a1cd4719535f8bfa09326c1c66f0ce60b0c9748e97004e008c0ff4787828a01b402b93910f0e0fdc9cd8221047608e46c18e8726be3a7405e8039040a4c9e993807ca71701e41d9841d005202e23c3d39100da19c433b866f271601e41f883b3065a0cec1e8807b2736088411d8d830f0e3aea9cdd38b07e24c8a9c5d3910996051c0c7867327163af411d831b062e0a1418e87351c4d4ba6036818f0cf219dc337867305863a5c03b823903f64e640ff8e7f1dee068c1188e5b007a4ba477f83ed27354ba602b80c907aa026c36888030d364ba4774539d883a02e29c8c4cb05864e4474593991dbd4e6e05c80d1043d4e6633980770cde08e40ff80330ce20fc41d953978ac6384a9c8c2c3028a0f8c0368057272e0fdc99f8e172722031401c9329044e3a1299fc3ed0cde08e499f539787c6132c03686710cee19bc3398e5100f20fc41d98033065a0cec1e8807b272e4e649c8823903fd4e66036878781920dfc3c353978cde19cc110822703fe3a12728c0571c4e3bc4062837f1ce608c4728936b813600f49b553959e12117c6f753938c6a18ac23b86711b9e3a5c22f8cbe9bcf36541dc8efe9b073b147608d830996379a9c8ce971afa3a4426583b91d191b6636c809aa71737ac2658ddea70b4cf4743822f1d8d4df604d936b8d9e200435c8066a6b3049408d534980ae04a408d533390d64ccc705533d845a4d2298fc03f06f6019a98bc50f26794c063c68404873b08b41618013002a053c1ce81e4a567015c98b527fa63e3bb41ee8efaa4b701ec0b652558d9e026a6f3c3b91d7936166d082271d0d1d4e9758df70d9b06b470946c78d8e08cc11a8e688d8f3a0c1188ec686070c7c60f42ff8ada4c120c7c2ff031e1b1c0b980571b8237346f5806d060636143a98def04661b346f34753831e1b1c6e082ff1bd602d433780b31b9a3614181806d02e6015c2fd85630ea6384c1128dd29c274aec0eb4de783ae1c643d786d701361d4e0628dc485ff063c0c68dd51b8a0bfc18f8dd285ff063c6e68303031a375411880b50166015c33782ff03ae158c2fd8def0d9b15b46ee43038166029c3378673034606b40ff8dce85ff015c0c7818d1baa1b1c6e08dcd1b8a031417f806d046218dc315829702e602d405986790cea19bc38c87110f5e) (ReplayFast.packedGroup 6 0xe8c2b18e3d03ba4cd271dc0571d4e0cd4974424f8ce602dc0c78597062e0c741f880ab06fe01b402b866f1c8a07ec1008e5b261208947398e3b007a019c35c86bd10021fc43b687332722093c2b19346a613015c7538e41066a00f403386b910021db4974c36b08be374a72dc66f016e02ac339837f031e0c5c18e8e4503f6080402b809b0da61fc438a87e51ca3063c05b867306360a1405593091cc9391602b866f1d0a3984112809b1d9e4ba4367459787e60dfc03685971cb63b126ccc59b173d165e1f880b706fe01b402b933908ba39a474e8e45044a4daa22ec5d106fe0fdc040806d00ae19c433793a51ca2026c19a86d124fe3664401856308ba11543c185f3074614d42d487cb18c2201c2cb87f30cc233da99cc3f1016e0dfc03680570cde368404d86cf24fe20042b1878d0be617f42024ee387da3b8a99ac6710ce62f1a992c335073d4c660a7800300cd4c460bf81811d894bce04092df8ce219cc761527f8da61fc43b886d110061bcc9c8939b1b063af273dd2f3013508b60a18679045a49fa276c4ed19da11541b28e7b072a3182935c8030f050dc602b837f06e13b5e161814c9d9f015c04d86cf10021ae403380051c253b0e1618bc686e30dac1b8832d066a496c99d8efa9c3715b46764d9980ae1b4436988030fe21bcc3b8836b1b0705fc040806d00260cd40a782c31bcd02066b98080847b08ec0c792de828b1b8c40092ce810308f42b5814501023aea23ac09b25ea046a11ec145047a3a8c1b7c2251cdd08f6040823d028a3aec0a3c18f00ae19bc339823b062e0c6c2fb85fb063a0a142fe85631d46386c7374145828a08f4040814700da015c1b78ec707ca3bcc6c487710fe21b4c04d81750ad638721b7c1450ce2051c0c7823d0a060204337877708ea0f741b7838106f636647618079076608ec19d85f71b063b3a1b7c23d028a1ddc23a83dd028e19c40c7850708a602040a1867906de08ec76087399c663af21b7c777031e015c33786730bee17ec2fe85630c1a3b047558ed7062e0dbc18e87388eef19bc11085f70c1a39dc1128eaa88eb05140a38671031e08f428384530a06020402b866f0ce611d41c08ec304760c5c2fb85fb063a17f42b1860d1dae3aac1b987398eee09343ac87389daf0cb419a925b1de13b0e76085191d8511d60a38671031e08f4283845300da015c23a839d81361b3c36988010fe21ae43b8839d06d511d60408175264608ec70e414586fe0f5c3388147031e08f428185090a0e114c040806d00ae3b6c7638d891dae051423a809a9daf18ac319857b1dad3b6e1bf83d700ae3b6c110823b04723a1c73481ad24d60dac196833524b63af2935c66f0eda1dd440087af0f1a1c6420481d70bfa158c2f84edb87ae19bc2fb85fb0bfa158c76d4ef387ca19c40c7850708a6140c02b8ef3065a0cd492d933b1b320dc292dc6710cde3c1603c83b29de70f94338818f0a0e114c281805706d60dcc1c0856d27653b6e1b8926b081111d61f28474847b02040a383f3047a15ac75d423d8102051c1f983eb047a15ac760423d828e0fcc1f586750cee18540408ec71db608bc1bf83ef07a601b40a180570c6618ac33786730af63bcc2d2823d013605145f14ef3831e015c753933b262108f636987f10ee21b3c400878d06fe015c338833527220dac2b684531cca13f42ff823c9db7051c1f983eb0cea19dc30a837f01023b1c1f783d3016e02ac0a186330c5619bc339857b03c207ec1008ed3028a3b5e992856d1dae3992769cd8900da015c9d78ea70bfe1f126c4c229046639920f0c0571d0a39842b69318810335cc0f0808100f219c4337814707de0ecc19d8ecb065a050c33c822d007e015c1c280670d76200c3b484dd069908b692d8d88810308b40a381e101020f5c39ac0790ce219bc1f783b306760cb439a83b90cf2050c0b6473580da015c73b8ecf035a00fc1bd80670d72200434b801701ba378a116c671028e063c0f083ef0a06141c22980790cde0ecc19d832d010208b40bf806d00ae026c36786d310021fc43c687710e6a39bc0f080790ce219bc0a383ef07660cec0c78503065a141c2298081045a01b40bf805701361b3c400878d0da61fc43b887350dae377239ac0570e6a0dac1c0837b1da6146476741e1828e07847158edf01020784161839b05e619e431b862b0cea19bc339829726aa4d3a715c671031e0f4c281850902fe015c1ee83d71b323bc428c8e271de604d4753831f00d2347c0cf41e183c24ee2711c057272d1b5e0bf806d0dad36661c0837f1de6146477846cd8bfe10121cec00700cd08f6284840883c30784040822d00da05fc02b84c71ce64cec36641e1810208b4036817f00ae026c36888030e3e0b0c11e8e731d4e06b499a81e0847b0204116806d02fe015c04d86d30fe21dc436888030e3e1bcc36788010f1a1cbc0ed82f3028e063c338866f073a1cd43c38d990a0e08f422983730ac617c42fe860d1d564c2c7154d99831e015c338866f0f0e141c281845306d60dcc1c085630bf63c0428c8f048f0f0fac1f98f008e6b015c338837f06d64e24201408182fe051c03686710cde19cc39a807907de0ecc019833b0f0e39ac9cc81fd040202047768ea31d960f6c01f8d892672388a040c3e507ae3b6c6cc931f007e4db40404e6b828619e474583d71d22)))) (q (q (ReplayFast.packedGroup 6 0x1e0e04d86cf0da620043f8878d0ee24e823bbc45f26b236f239cc12500c51cd696986b88b2f02040c786710cde19cc6fe8e8700ea165a379c081031e19c433786731c063a342cbd30d02bd160e0c181871bd513b6038837f00ae19bc22e809b0ac61b3c2f988010bfa4c0222ec05700e24bb49c840819ae602021d1c7e90eca1d8c19241e18692324a0a6d2d90edd051e06480c71d550206040856b029a020433783d304763932040c08107463aea040c4ed08ba07840a681430cf20f7439c814d07c60f740a380810586160c39a8e2a8b07076c33c86710cee19cc77b83b9043636541028a3889db07840a380810ce218dc31586731d820b0c73b8de305120a5c588445d9d3a0e8e04086790c6e18ac33a832b052e08b69b08d6c83c305340a3808103c2093c18183e504590c0e33c86751d8e0cac71b82ff863e35b2127d3071d6907860a681e11d1639ac9d341e1a7324ea20a6c14d0ad608f40a6c14d03c24bcc75d41fb92923a0a0f0c14d1d760534737814d0b2e01b402b81fb0d8e026c0f093b71dd907860f080810cf219c433a832b0606385a0a6c59700da015c0fd86c701361b4c3f887150da2200c379824f029a0b0c73482ff1d8d0536040806d02990dc60fe82010f89093e040814703f6093c31586330af6165c03680570d8e026c36a87d90f5a1b4c3f887710ce20dc47418e6107463bcc2768e7e874702dc1f493b1066a39ca1b8c1fb0b2e1b1c31586330af602043388e1b0102051c127806d00ae026c36888030f061b3c40086b9263e0ed49928efa849f18ac319857b0ce239dc70d8f0083f7051c2cb806d0cde07ec771824f1b420dc41d18e69035a388c1b743a380da015c04d86d110061bcc0408ed686e3051c2cb806d00ae093c6d0809b0da61fc438a86cf10021cbc0fd8ee303c202043378e771d8206b495b8e23050a17c49b0935e849f165c0fd8ebb028e165c0fd8ee303c201b402b822701361b4c3f8871506e107ee0fd824f1b420204036805701361b4440186f307463b5c73443a38da61fc438a83ed00ae19bc982856306df18342f8424f9b4207840a38e771d8206b40bf8d81040639520fdc1e1028e0204036805703f60fb499f87771d0e05fc04d845d0da20dec4018e890de61e0c1da8d83073e379a0fdc1e1028e19bc3398e771d223b041188077047207fc0fd817f034608046c041e183c215ac0f0814726823aaa0f0cea303c202041d141e19d3a05fc0368057274a026c36888030de63a740bf81471d560204036933f26e205320a3c1e107a602641eb83db1dda051c12783db07ae0f5477683d3010219c433786731d763b7c03c83b3273239ac19d82c31d960e146cc424f87ae0f6c776866f07a617dc11c8e8b0be2020433886731d760b0c5e283fb0b162e7a0f0c24f010207841fb86750cee18542c1836e9b0301b402b809b0da61fc438a80810fca075414293608b07160c776436f83c23a8a127c1e1049e3a8c6c0836f028d36060c7867304760c6c142806d00ae0fcc7378ee9044a06046ec809b1b023a2a127c24f0b2f05fc0be8dd4849f078475d80810ce219cc761806d00ae0784751822701361b4c3f88715049e0dc6745866f2739093e040806d00ae19bc33980ab016e0fcc9888e6f1d7608c404d86cf0da620043f8872f0e2a093c2b185f30bfa1f14126820126c207ec14292b71d15093e7378057260a4c3a0f0c3f7010219c4319862b0cea19dc127861503c206742bd85831c3639920f0c3f70cea19dc127861503c2020403680570d8e0dc404d817f1d8e160c74e437187ee19d433b8615031e19c436987f10ee20dc4229850707464e542c1c5ff1b110e8e31586330af619c47328e1b1d69093e0f0837f010219c4337824f047617dc2fd858318c1093e0f0818f0ce2093c0bf93110a0e140c22985091db5093e1bf806d00ae0e8c6d0809b0d9e1b44369880110061fc435c86f30ee21c5412782c31cd24adc0338069000e0dac08a8dd487470e8c2cb93a5044a39a22cbc3a303c20dfc03680570cde026c22e939904724dcc93f445d80da015c04d86d30fe21c5436888030de61b3c400872f0d7202043378e611d0e3b3c0338563000600142f8814f03aa17f417a824c87473a74742939904723a4c22e8eb0849f02040368057263107861bf83f7010219d433b824f0c2a0e8c0f0817f1d8e36242ff85971d3936263388cf48b2f015c7328e510ada1aa20f0c24f0ad6093c1d181e106fe076c1d180810b2e4b7c734459780da015c04d86d110061bcc36788010d7202040a18ecf00ce15b40018ec726f2053a1d1c6c71b1206720f0c6770cf219bc05b80ab0ce6050c1fb837f049e07840fd821f040201b402b809b0d9e200435c878d0746165c1fa8ed31cbd165e1bf83bd080a17fc98f41e18c5618cc2bd86750cee18540f08e98874739947208eb5034a4aca127c0b706fe063c02b866f0ce60fcc127809503024c4473f8eb1062e0c6c18e828507464e2c74b43a3816e02ac337867303fe07ec0d1820125c5093e1f980b700da063c02b86730b2e0c6c142824f1cfe3ac4112809b1b02396a127c24f03b60e8c98e822b1cc90e8e127818f016e19cc2cb831b050a0c5c18e83f106fe01b402b809b0da61fc43b887151c760e8c9cf8e72874701b402b809b0da61fc43b886d110061e0c04083352722) (ReplayFast.packedGroup 6 0x304104804300f9026e11e809b05ff01a46ae422d802e4a5c38c409b80e2050c43580690cf219d46a88d4d1a6e089c02c818306564c8469e809b063e4d4c10087e507360bfa04dc07100d235349908d371a7a01640c1831f08ba34cc06b81230982062c6b483df01361b3c36988010fe21bec373819f0232046c14284e3045913060348d3700b201c433881990dfe1c043f887d90dce1b5408d809b08a60f4c1ef85071ad111760348d491a9a19e4338867702c2038c697821b25620814523818b097e35a21d9c0d70246046211ec23d06e301a469c423d847a0c0a1b7c2390bf50c0e0348d50849f1f643d684e8847b19e431b862b0cea0cac11e8e731d4e389c18f82971bbe0a24595423d8c6e18ac14b86750cf20cac263822c83af016c0eb41fb8daa026a0d1c0d90291063e021815f817e4ca2040c4ad0a5101a603480810ad5051e3ec86e0810308f4034c081031e015c338866f0ce601a46fe8e9d1baa01d40af8d73005e00c406a80e303463af41d98ebb016e0f4c1f883e907de165c0ff93851d8e3b140378185028e026a0d1c0691cd201a46ea81a302ee38720d1c0691d3a02046ea8dfd0ce219cc03a818f02be038c6d881251ae631bc35c88010dc61b3c112807101aa015c04d811b07a60f7c22985071d89051e02b86cf0da620043f8878d0dce051c6f187771dfd051e1bf86cc80d313b49d2867100d201e4040818f0ce6068c7518e011cde031c0af80e3028d068e03493a5034619bc3388079031e18dc31586730c6a093c0af829700620ecc0fd83e907de378c73b8eff08ee0a2422f8b5a849f4e940d1808100ae382c6fd8df526620f940638753049e496c19d8dff06f63b3c354800d03ad093e0408e0b07ca4cc46fa86710c5618cc2bd83e907de117470287e91241068e3378081031e015c1f8939924b600c419d92b11bfe37ec7008df525d637dc01f837b018e019c35c88010d9e1c4404d930507ae158c1b78e0480d313b403486c7034619c43398075031e057c0718d730da201a436381a3010221ac1b884c1049e0f841cd830289834d4c03886710ce601d40c7815f01c603546b9805701361b3c36988010fe21ae437386f309821a646bd8dcd0e72369a34cc07100ae026c36987f10e2a1b3c400872f0402020443582490ba6384c0ec81a505123722260c0571ba636b43b88e6486e319c43398075031e057c07180d50dd225220d1c0811c161e1c6fd8e031bea01c41f084c1018e01dc040886b00ae19bc339809b0da61fc438a8dc1051239ec0ea85d303460dc22c1c31f033113060bc8df088bb01dc02b866f0ce602dc0ff81a31c26075c2c186a906fe1e0a034c06908ba01d40c78d730ce219cc0af80e3274a39bc27681479bba1a646db4069828e01a42768d730ce219cc03a818f02be038c9d2932304721304368ce731bbe36e434cc289024a1baa276c18302f23712260c33507ba01c49d286710ce601d40c7815f01c6035402b809b0d9e1b44369880110061fc435c869b0dce1c5426084ed1b9a369c34c935889db19c43398075031e057c07180d500ae06b400b803b1b3a0a2495b44c18ce219cc03a818f02be038c6d48dcf173e3982034c1470102380c19a83dd010237ec063818f0cf219c431b862b0cea37d426085070a0601a470385190946370414b8e05065637c4144837f063e2c6a034c671031e141c229808100ae0e041b5876d10021ae403481351be113060408df5264608e46fb81ad07ba01c411380c700ae19bc2c1809b1c261b3c2b188010be21e342fe860d1c0a0dfc2024147831e015c338866f0ce602ac05b83d307da0fcc0a385831622057c01780e303fe13b42608edf1bba36dc038803b024a3922276cda11b0a3a12260c673016e19bc0558671031e2c440af802f03fe038c06a83f30b060fb40a383d300ae4e94260806f01361b3c40086b91a8213b47398ddf173e36e26a0c1471cee378c6de8b9f824a31ba276c3d3274a0fcc2c183ed028e02dc2764b1181020fcc2c183ed028e0f4c05b8dfb1c063814700822709d9252602b8def1d323a0c0c18289257e1bca374c6710ce601d40c7815f01c60354040886b00ae01c41f085a51cc236a46e781250512046437487d90daa026c0628e168f0f02049994783816e02ac040886b031e19c4337867307d61e1c1f78e051de2057c2d2802f03fe3a42379c0571bde36fc3b88e8289830f4c05b80ab00ae1bcc7308dcf00e20a2404d92f51aa911760408e0083f719cc05b866f015619c40c7815f005e07fc07180d5010221ac31b862b052e13041f781fb030637bc6ef85a51b9d07ee99e80c907a60204435805708ba2c44037809b0da61fc437381fb00ae15b46f78dbf0ee30a246a0445d8c5618cc2bd80c907a6117473989491bbd130631b862b052e18cc2bd8673016e19bc0558671031e057c01781ff267a03541bf80c907a6020443580570b061dc4260939300de026c36788010f1a1014201850f0f06174c71b47838ce233b23b8c62b0c6615ec7848e7f1bd615b44a444c1a67a0dfc064808110d6015c3c18b1100de026c36786d310021fc43c6877108064e8c2718def09823a0a588ce990ada39823c1c62b0c6615ec99e80c900ae2c440378782962339846e7894985122e023f4c0811c1637d42b6862b0c6615ec11a80c907a6015c2c18e0912a2)) (q (ReplayFast.packedGroup 6 0x4ad635887faa567395492b52978b96167a942c4c7002d49fe1128229215549de1029276a083088c1129040a4ef01f49ae9366a4ab05f406e81489db7010c76d4f519292046a784d1cf23de031c1f08474889b01242264f0180ee08dc05c4eff8b8216da77dc2d3062503a607492ae9def1a6c35d4ef380c61aec99b87bc9de300ec031447580b211d2776c0a5014617da774c331065e483234cc223048e1a649b34ee38b96158276fc223034e080c0f14edb841201f476bd2fd04913b4e2ff824c9d9705dc97c811c9d8f062416a823706211d5e16a87569d8b02340b84ec38a5a154a760c4af0a493af634686869d7710e426a4eb5846e0c626dcc6410d1236e2758c5bd0d0d3aae1f985f89d4f15443d787ce9d471a243434e9d84f618742ab4e998e8a09da74bc3ad1bcd3a4e130927c9d2301ac0378e509d1709841414e89811a05640b74e878d1e1a1a20fc68f083e14a2173c2e70d0d3a160ac8e83875a136273fc74f0e7e261a73dc53d0b6939de1d684d29ce7056426a4e6f8c861b9a735c6910d0d398673082789cd30d042a84e658a8214fc01a4e618c32199272fc2e30d0d396e32486651cab4d5c1914e5184820832726c13f02d5391612a82c89c8301c40378e369c7b1fdc3e74e3b87d6108c05c4e378a5e16aa717c23705aa4ae2715c05b0eea4c5495e8e27a63600340eb4e2380e20f843d64b7d96fa3c1270ec36d0e6a019a709ce131f6e08d47e24e1b9c363d440c38f5c9c37060c0c28fd09c2f150c2da4e138452089c7e94e099c0e48441c392049c0f0dec1c092089c0b38147bc80bd206d381606280bf1e3d37fe27c843909a537f62e783ce9bf702940518d510a8617da6f8c4ad0a45369e03e8da7033537be18f81790dc537ae0c182890231379e21c84ef09a536562df8d949a67080c0d38d329bc708b40eb4d898dbe1c2c34f8d8901fd377e046816c9bbb00f403346e18a961b826ecc31503ad37560d28eb7062a07526e9c3d90f59373e2e085ba9b7f0c5c18c82e51b7d35ee01c8d7a9b9b14b42ab4dc9817a371601c80629b8319b425d4dbf84ce49f26dec30b017136e62e386869b3306346cc4807834e078c40381ca9b6f17e42fb8db18a8616ea6d6c32f06d517a62f480b89b53066c03f8da7a66e1bf26d0c92106b536761f98d509b3308ec93b4d958a7a16ea6c4c3470399361636f86c89b0716f42dd4d818982052a6bdc7f900c535ce12a82c49adb0a141884d6984ee1cf43ae83208a2b14540cd4d658c2618443434d618d7e1c040cd4d5d8cda12da6acc19b26c6046a226c44d01f935563d692ce9aa308ec2fc4d4d82364dec0a54d4981fa35160a386a29a830a1435b41e5835a4b8438e81d503ca0a1416083109a7b34740334d398c8a190415f4d378c421cea10cc32f06d9085610c8685042934ce111934503c534be11d831698df17043434b9f85820c741884b11800a291e68e806292931abc0314921867e0cf431f489384760c62403c70b0e41201611288038182010c10487e690034cdc35047f98d761fc699b807e8fdf35dc0ea47eba6260db23f4c1812595002603880088fcf01ac97f445d80d611723eec06b264d1f6e02d8e128d53017435447d982ee4ad23eac06f26d11f461ec88928f97089c98546d784621b5a3e4c3df260503ee06c80fa876705dc1d947c782ee4d223dfc17726fd1ef603593808f6f08ac997450180d21402033c05700cd018e02b806280cb015c032414980da05220eac05b03a9078e03781e2829701b40a5414f80da053a1b6c05d06d901f6035807c874301c41d0436b80ba0daa1b9c05d06e5076602d81d8823f016408f411b80b2046a08ec0590239046602c8118873f01c41cf407f80d601fa0f2c06f03c91ed63fc87ee8f631fe43e3477b8ff21dea3d7c7f90f791c9e40287268d3f1fc434f470b8fe21c2a36fc7f10dbd1eb640092548d2f200434b478190021f523b2c8010f011d8e3b287628e8b1d943a2472d8eca1cb23d2c7b70f691e763db87a48f2f1edc3ce477f8f6e1dfa3cac7e70fa11e2e3f387c88efb1f9c3be47878fce1efa310c8070c411e0e40387ca8eb31d643ee47778eb21ec23b8c7590f291db63d787da8e1f1ebc38744378fb210da3b4c7d90f591c063ec87008d37200c34d470990061da2355c8030e1118863f58620886f1e5c21b40178d56005a353c6a7002d1a8e35180168d3f1a7c00b469b8d36005a34bc697002d1b8e06280570dc5068e0ba81a28eaf01dc94242838c8a0a0a2dbc66f0b6d07fe03b81fe83ef01dc0fb41f980ee07e20fec07703f90b6633982d889ab19c426a45bb8cde16ea26bc67109ad136633884d889a719c426945618c8615822dcc66f0b7116d633785b485b719cc16d42d78ce60b5a3aac0691ad11d4e0348d648e7301a46b0472b80d2356238fc0691a991c660348d488e2b01a46a2471180d234f2379c0691a6d1bc60348d328dd301a469746dd878a1a1a35ec0cb02ea0364097803b18de1aec35e88030fe21b7437f80fd09be066a373c5cb0d0d1b8e7178062834701b40d146e18a9200d236ac6950d0d1b4e3a086d18fce1caa367c0c718dd1b3617686c78b9e085a34cd2fb0e3d19d63aa83048b2f140c282843909b113b63d78756898f1d643c544c190021bc222ec22501824adc102936487370fb41e6423d80d6) (q (ReplayFast.packedGroup 6 0xe241ba858704e21d649f693ce9de304a48c2475984e204849fa83890eb20dd42c38ef1024a12ec8a04ef18eb24fd4138838902420dd42c384bb21a50ffe87e8125210d0fe674e866684e3114c9fa83850eb20fe41ff83fd06ea00a400c93fd273e09c41ad8ef084e309c422983851de34f4c899803b01ae3bc48c2427188a64f740a08271223245ac851803b01ae3bc64a487c684e31574321854f004a009c778906b21fa450c886803b08d611a40d28eb70c7e1ae435d86c109821aac39b81cd04e63bec896829304e20b0416981a321d53bee3e591269de3190c2a784531df641dc1008ef10d721aec96a86ab0236000c00880d70396425a83bd0770d723bc675b8ef1212d41de02a802725aa046c08e800b01ae037414487ad20ee42fc115875721613bee0128027012a060c0be817722fe45848a9919708d611a46ea863f050a0b4c77d82ad04e150061d685b4a7fb4fd41c283890eb20fe41ff837527fa4e7a9ffc28904623b2a9fec4530052006409f9235232a0d6c8a0817723c6009c2a791c1007a3adc0d286b90d764b5435587c7023a072c00580dd051208043ec9159244a08ac3ab91fca7f7126c2478906a7f3114c25853f789a2140a9fac7590a263dda9f7c5cf011a0f423acc3fd0eb24fba9f9c59f0ac63ee47c593f1834a4e5a9f7c4df12054fb609f84baa7c70dd425853b3815e02b4142831927651d661bb837f07f2161c9f187591fb94fa617283168eb30ddc1bf8f5306fa3f6c1ba84bb0962048409f84531eea4f4c0bb80d702361b9493593e9097a1d647b284d11fae4fae19a839ea7d302c40568502a7cf02b4012938b255d4f96014801927c14f8e014801906ea4f862c8835aa7bf02bc056832706314f7605880ad0ce2140c3aa53db90de22240e08944a7b314b42a853d785124bc29eac1c10ab1361603f8d8501f9161e33685869c3b00540028e1ca7a74f4c1bf838521854f4e79c83771e6d4f462cc8914a783044408686a4a77b1ae4969836a8abf00a400c855f06b523362e686868b0f161c9e088cd277a490e7fc837f24854f3e1bf9141279b04a48ca48cd8b3a0af42c38025003220c415c82b3119a44047be8125021642329e5ceb70d72074c3d64587857a16742c34d6984a635a29e4c37d07123e829e3cd3704ed4f0615e93c0a78b3a6476153c39ff615b47f2524b815a452492082890ada48ac449924aa78319b415c80b1013e16742c48599084a161c7f9914923d649048e2919b242e04a44668225101220fc1b187d88b0f161c41c8831091e20ca9ddc0b1015a14149dd850291c73e9c88e812922dd121e9e084871222127446f4487890e122c47153c1907220c424188348b0f161c24b849311c5161e47a849d11b91606058809f0b02161c21253bf9ff23d7422c8fe6a77b02c405685050a06194c9ddc43908e54ee6012801905de042a9abc0b1013e4d5a9dbcd6508494ed60928129211d4ece7ae82891fa14ec626f88fa9d8b0bc476253af85ca05640b553ad8e7a09e2466c8e31062065c46653a9825204bc83753a785c21a1a9d2c11511514e8e41f883106ca20d29d0c839273f137c419539d8b260d6a9acc0b1013e4d629cdc6af02394e5e11287daa72b1aa40eb529582fa05fc94a5393834a4e4611981d69a7b100c69e8790a4ef45ac1bf916c8fab0cbc1de8fd88f1308a4060931a899f133c95745e1874217843b6878885870b0c10287d50292000c00892768fab1be437b87250d961f54002807ca7170b94343414f8996053a9c4c06f00da3ecc16a8f6aa4ef088c93b4dff80b206149a14d4d874a37fa3acc17d01ba048c6a6424380e216940d687db03ae1edc38d82430eb217829c2c1971caa199a9c0c2f102da05c407192aea6ff1e0c39d537b8836149a9bcc68f083214a274ec7f50f7615423cfc67305be1a1a3cdc3490f36114430d861f0aae4d0413c479b8f361e7c3c387451d394dce1a493718a5e1542950d3710f0e154c30b861d0cc64a8413d53718e821fec13d86190cc54dae1d683cea6d319f41d383cc9d4f14bc75385a6a6cb174c9b1c5350b4d1b1e17886c68437023410d4db180f201dc6d853618a5e154c74cce990f854d7e03980770b9a08726eccdd900cd4d7603c807509ad4d663068424a6af1844212534980f201dc6ca8073005a006c2e09348a6ab1fd439e8986a69f126407b92a4a347171c8d15349879e0f34209835aa68f192c93053458aa64d063c38740a67f1694301533d80e601d40b7533b85d64b0299cc0ab014e01e403a93230a0a135a8d1c07900e610641e65107a20e0a248d1528f8ca24a3a99ac7450f3d4cce2bb863ea6631ac4300532f83ba0b242d487958f2a1d4235ac28f0d6a198a994c52f0aa54c9e325828f0cca1ad635a87fe85cf19141735325884a0f32991c07900ea4c7e21c84d8a63b0bac0b653198d0a05b2989c64525394c462098528a61f192c12c82f525294c360da81b70c7d4c2e31f81b724f94c26037822326854c1e02d81a50d2d4c161f083350ada0dca981c0dd08e94c0603883df0f594bfe06080cb1e214bf60d281c6a5f716840fc43bb87761a1a95fd2bf195d4be665584dd19d94bd665b92f389ba33da976c4dd18bd4ba62ac92e3a4be198a96fc4391ce54b3e2978556a5973c0405c807524f94afe26e8cf0a57338f42d452b78c06) (ReplayFast.packedGroup 6 0xf0c0b846af805200642b7c57f06b512e687090732196423c9da80c5078635ec80b43399b661bc402a833921ca438485490732196129c28f855f211e4ed41da909b018a3adc4048de721b600f40d286bb27ce0cd483d80dd0d350ce62298db30de213bc19c906f218e437c2af851b21324f9c8459079018a4ea406e8eb708b71abc3e343399b661bc428e85192192157c1e182d3a7ce05a20c7cf4106720b4c2c384a51e7e0df41bc90911e7a063c79b42d383ca3d0419c845b0ade205c09084531e623ca469886f106ea02bc05680550052006484884b91e7a4f4c1eb837d1e7e0d6c234846b1e5a157431f8177019a4ffc76593031e6a0a1479582d3063515be25381408973048422987731e59116e22d837d06f23cf479b9091031e20e4250893a831f34c4378837500aa13bc28e83b50abe3cb479d8f2f07864f9c03883dd1e16063c795445b88a63cc47948d310de20dd479f845b09de146428d8f2d1e7a05dc06693d307ae42442af93e70d0e3cac03680dd0dae1adc79a828527bd116e83b8f3e86733d041ba845b0672161c24384b91e7d0ce67988f291e5a15bc79f85191e7a4f4c1eb80cd12320d9483690910672427603580711e160ef479d50919e620894799506d9e620694797433982ee1f6a19bc1b1035e1882009c56d04664c6c98a837300260ce419b86b705160a1c77dc661129b18843f9456f8256116441a445b9e82050477d81410a323cf49e98375005200641ad8377095e11e4794891906ca15fc4a688fb1226116c23084510d6619820f2c3750a1209c40f2858720da15bc79f90771e5a12c40908f3d0a120dd422987739e5205dc7988f3900aa4d647998f4324fe032c1f2856d0ee60dcc007801308e91dce3b9931524f64c6c005811aa0ef0dd425d456fa0da14242c381e506ea15bc9f68fe4a0db142483b456f86ea161c9f6856e9e1308243ee477f804a0064989810a8adf02c404f837503ca15bc21293590b0e4fec7fd8fa70ada16149d8477b8cce0e443bf87fc8adf09c42c3906d27f63fca2b2c22500aa4dd49a193970d364af42b7856701be03840ea862127821fcc330884683cb0dd42c3877b27da1dec138837503ca0dec1c0856509be199c3fa87fd0ffe1eec39e87a50ec6145c26d93dd1e121b8c9ac89552122395c13e8d65050221ea848c0c500aa00f484891d923de447447183b5045205dc03191e91c461ae2848d089226e453c1da83e50ada451c9c98335073e49ac3895089834a089401e80c502521efc03182870d721aec13c92e10d5607349ec81d692ab473c904921b225646bc1da83e50466485403887d88dc703148a491eb238a04a40bb803d034a018c37186b9063a4b844aa8321210308c49d54f09818a02c404f8425229247ac8e2812902ee00f40d280630dc61ae418e92e1242e25568f59149044a1efc0eb8285249515960f2838104e20dd42c380b1013e159421291eb238a00f40d29217018e0894444884700c6375415b82a50d72492c97081d691134524094919a8acb07941c0837b0ef609c41ba8587005200642c2894d0aca4f842b4d23b26b248fa2b2c3e50ba2161c40f838106f60dd49ee83650ada15942b48e7923d647649ab8613076a1a1c8e791e9050208a4444895511c6211a4aad1cf018e447402a812122de05dc7658f0904a6038469b827883cb161c9fd908104e20dd49ee85870162027c92091e3084a4d649229211046642244a685912382465401e91e3103e031c1199141015e02b409481770f7e1f6442393ab00c60a142ee82b70562489435c895503ca4f6c18881ed23f942268f192412422031c8a08ee5015e02b433387fb0ffa1df43d2838b0a2e00fc09481770f7e4eac1428d650dc6489418e82e50621420613883750b0e02c404f93fb248241d62c28424a0db0dd42c393ec9c0b1a443cf47b38e7a09f23bdc27106ea161c058809f1c0a4344212935921ae4fec84b90b7018e41b42c88585128a253483a87b30ef60e2c1a48906a0eb207c851823320d6145c3ec84db07c2177449490cf075a2552836c03d214608cc83590d100aa199c3fe87a50a2e04a40bb8eb70d721aec7119337219e01fc832c3b9201d38161388e04a01b429c11280c7034a41bc056908b275205dc3df8eb727560a1435c90c125c2224c0eb856d21c538161c093dd06ea0dec6d985e121be431c853906f0b0e00a400c8027097612c41ad812108a6422c2a79099018a05dc01e8eb7034a1ae435d92d50d5604743e381cb21760a2406e82010406430483c8757216536ce01480190c860d6c6d945e18162027c212935926ae38142f087bd85ca35922f0d0a1219a15b411983e50bfa02bc01387bd218a0cd42f085a10b4a07fc85747bda14242d406390cd046602bc01383b91aca403417881f7215e0814995935b0f7938162fe83b507863594172906505e23812832d09f200a0bc485590a5015e009c0fb85b9213a08142d288669c0b01547029075217a424486e9019018e0894094817700e20f74724c0391c91381602a83e520ca3814844906d21724044094817700d600e485850658ada08cc1f280af00aa009c03883350bc216842d281f920ca401c8569081007202f409481772163018c68e8788a0ef161c9fd4efb86ea1d662c384b084e34fd413883750b0e12c41c480b1015a14149214271a7ea))))) (q (q (q (ReplayFast.packedGroup 6 0x90c4268fe51e563f8c7aa8f8d034a14a4349868f1eee3eec09580cd10923e5418f891507f623527cac0af015a369e7e482a5063121364268ff307ae3e4c2948fa7034a3d6c05780ad00aa1a4c7be8fc102ee033411289151f9e0c6414281d51aee208498d4915844a05dc02a8289063e075440792ba909b0df47ac85290d263dec7df812b109202bc05688d9063e0a9418c8fcc8e631aac39846d78b921a1a121d06d031e047c12187e700aa1b5c820884d1fca3d6c7d38f7d1f263f6c0bb804b1f82032c48a926906c6059c7914363844a069410487dd00fa0d8c3648d7703ad24567d382251fca02bc02a8027076e173c2e083c51fda07e479183dd122921360f2818f20da047c12186d7208214743f380af004e42947aa8f771f1a3f54095804b1f76369c34385cf0b820f140fc8f1d1f2a208c158884c9b4f3eec0658f5502ee059c1728f1d1de2369a852c3791ea63dd47c581771f72032c852926905e221cc10481671e3542967cf82251f1602bc02a8027076e173c2e083c51fae07e478d83dd1f2a010c3ee50419ac63d8e6ab83791aa524567ca87dc8fcf02c405686350c5619c423985068daf0dd438c83c107860ed4836818f023e090c28e81e5122a1e7c3f3871f24d20c9c0b18fb71f763e6c7e08f711e9e3ef478c8f6308b20f7405f86d68fcf0c743f382e985d2087a3f3cef125fe02bc02a802703ee202c8208f990fce3e347a48f931eda3e3c0bb90a507ba4b323f3c0430fcd42960958177033d3e6611282231f31410697f80551e3a3c4478f8f0d208205dc1ee87e49de302bc013820103ee3e5478982031e2d24561ba871907820ed4836811f0486245493482e51de1213642682bd054a21bc428908f8c9641e696b92909de30dd438c83c120da047c12183b5122a49a41e184191de13ed61ba802900320d6a7cac20504123e12778c0af004e0bc40fb88731daa3c647c38ee7840e3eb276ac95d0482236248ac0af015a19cc18b809a8e3300a400c864306b5090e7fc8fe708de4efc1be83791fea3f74292867d0cfe1a4c34788d1122a3f0c1e18241043e216a08fd06d031e0dd476a811f0a32147c7bf8fc31eba05dc09f87551ace032c38c855b1fba090c93147198cda04fc7d487551ace02bc02a80270ab63f74121868705020afc178816705ca0a1479281f7008a11747da42439f5208947f380af00aa009c1db85cf0b820f147f781f91e4a0f747da8045042708143ee411f9daa41b40c7837500aa3b9c10987551fea3ea47ae837707ae04fc3368fdd0abe12dc3bf8f9508a61a4c0d293b31efe05dc0668fc3044a075438b8d7724f64c6c005811e8427063c8368ed51dce0dd428d824306ee04fc109802900321c5483c8f9e8ab7157c3bf4213816200a4109855b0efe496c2d7d2db0135156e00083d70abe3d4c7ba866d02ee03342d742138ab6157c7a98f7502ee033433683d704263ebc03785af8b96171c9f94213815e009c10981f90b7a16fc2d793f300e23f5a109c5cd0b92084c9f9806b1e35156e05780270efe19cc33781ff0cda156c38c4e0f804a0064322810a8ab7156c0d6806f07ae11e405880ad00520094067877f0de6496c17f92b11c1e0cd42b2455b8e3e352c2a6d3b90d0d090e836818f1daa090c773446b82b2099c16c42439eb23dec0bb866d027e357c39c851b06ea009400c93b9021612dc343827f09de11ac234863f0ab63e9405880af0052009c2e785c10b8e3c142a681f90bee3fac2b18fb31fee0f7411582431f7d3b9e773892d921613744964ee79daa063c09f906d1fce19b42778375096d3b56836818f03ca3b541bd838500d23bc428c851f2286465c773813f02524ee44198687069242aa778d13f2326031409481771e5e46fa76ac18f027e063c83681e51daa146428d908f1de24292855c5cb10754296062806906ea009400c93b902161914343855f21520dfc89990a5236d42a60629135237242960bb8f2ea11f01a41ba80290032423c83bd18506fe462276ac06906ea00a400c8ed520ee423c8c65079a0b20d6a83bc51f20ed41662e5877e9dab3bc40628ed5228605dc79791c29dab3bc41ba837f20f2147c03480af004e429476a813f27721a1c1e285cf0b8246ec82c882303f2082410391f2a14b01a484dc0290032423e1ad85cb20f704fc3bf5079818a452c0bb8f2f238d3bc603483750052009400c81211de20d6c08586430b964a7428f851b20ee04a48a1837f229541de8ce837f232d3bc683b837f1de244ca83bd077226a04a48c450778a3244e4094918ca0eb032c2b250738162027c83a506d83ca24f2430c2f110c140363fa873d25213cae8f193c923c10ce68e08389237d063e0c78f3906724344064906b03ca421c0bb81291e5e425a499c83309de12e626e88368673063c79c90d520d60ce428c90d3028204b41c390c3097220d4357c47d106512e62778f2b078605a219cc1e5031e0fdc1ba80b1013e161c49d84250b22161449989370672125447a43398b0e24ec32386610ff61df41c5834911e9063e0c7837b03ca0dd419c84b91b661bc42f044b986fe41bc25c88390252422a25cd099056e403485d433986ea063c1bd838106fe079419c84b90d5e41bc84580c502ee4ea484c8f2f9ac23ada357c519219241c4846814102521abc9d14f2b815a009495782e51d97) (ReplayFast.packedGroup 6 0xb361ba872b0026047c1da82c320d6433c0c283df0e560b0c1e1900f0cda3ce4035906b2146015425d84b10242114c00190b6858704fc9f6866b0ab5090e1da83c10e32147c343855b02c6129c26b88f109ba243a0f2c77709d504b632486648027047c270846f002604b412183e305863f047f98f5b1f4e033c112845f102a37fc7c992bd034a075414282891f9e079414085208587090c270846f06fa115429182c31221090e270846f1fc63f947aa850b08ae148c488412d89c211bc12182cd071244fc0968457106a0af448b852309362442166cf2b09c24904908914107b2089419c8523232a143c40b87d884871384237838106fe47ac8a4921711121602009c11f00aa004c121837b07020b34286912b226e031c8889101007a0f0c0bd8363204d143608f824308be138442642cd89c211bc88e845f1231090e08f84e108de090c8f182cd2231090e08f801300aa090c8a09127070e031c1129133221a43f41da803d026a05ec89e806326021ae2121c11f09c211bc1219211059b115c48c42438026090c09693cc8487089400980c7023e061412184e108de1bac9d5828505160a1c1668457106a0af41588917254621fa166d2250a4a0a0605780ad0d260c62121c06909c211bc1ba80b1015e02b404f842504864d6414092111dca45048f19245018e08946b2818507ce465409487bf27560a14912832706220b3416791fd22b201bc3f4428186ea4d64270846f048602c404f842500d202bc013837b0ff235942f0850d018e22d4456805f05e2059c17281f7119e0a0488048cf89c211bc22f812910b640ec1029174916b0f8c270846f223a47bc8b7845f045220543ec91a6915b031c1bd84e108de01542c09101226e05ec1e19111204e00f41b1458187c601540c2845f102a000a286c37b12aa45f2001c0c7044a1eb423a86b90006018a121c375090e11742418489057a24ea009c11f09c211bc28680130486115422e401386ea13842378fc11fca3d6c1f1818508be20547d38f5b1fca01549ac8ffb27863df448980cb0b02004c48b450d823e13842868fe51eb6117c426c46f12311436286811e90171a3c292450d89c211bc2868fbb1eaa115c29280af015a19a4349891711a23ddc250831f1b4e20d2286c4e108de11542928669122e1254478445d86ea02c404f8425122217f424d93d1122d0e2e3498524858714347bd42439eaa3ddc22b850d1221084e77083851d910796270846f1efa3fcc7ad850f08be24420c7c56d2725047e121906d023e2134294906d023e090c1c5821307020dec0c7918b226e476470380c5025205dc3df822527560a149ef9220831f063c836811f04860e2c1c0821303ca440489580c5222200f417882e50503059c813911d044a02bc0568055004e058c0fb90ef224605d422e82c3050a44bc175831083cb047c121838b07020794140917d018a04a40bb8f2f235d0a0608f824307160e040f280c7050245bc47181771e5e469a3bccd6100c50a06121838b0702047c1da828107860804467877900e2416a140c11f04860e2c1da906d0832063c0b3880b05023ed243bc1c104fa15669a085588503090c1c58381023e063c05880af015a009c2ae93b905020bac17281f71b9e15fc2c982a50bea235c1888877115a252c144856d245d21de1208877116a234c9aa92a89017202c467c22507020ed43bc903b20b60f743ec903e8ef30894063838100aa00e403e86c91a3a35dc031812922ca06941b1811103a9084e1ba837b07021fe442682130ef11fe638c8ed084270e041bd8069015e01540138687078244dc8ec8e07076e031c112918b247205dc2e785c1078a0f740fc9057042647ea3bcc38106f60dfc03483751dfa48ec2af8686871741b408f8243109a14a4121811f0ff245048ca8129018a07941c59235007e018c8a0919502ee04a40628d608717047c3fc9141048646548f183f706820e2c8e087790f761cf484492108ff341b408f937904860e1c836811f109a07943fc91851c1244cc0bb8129018a3b248ea80690f7e0a14144921d119e0c74193819f0d0e1bfc1e28d1d1b8a4152467d1d5044a3b2403480af015a01540138311112648dc1728687076e173c2e083c5246207e482a83e123f2084e01c82128ff30dd4836818f023e090c42680690e320f041e186870ff20bac178855b06ea00a400c835b119e215c15e849510dd233e46784950b26235a467c8cf0482240a46bc95b0482235a855c0c7234a410c01e90a584123bca3fcd12722f2412c8d6812d018a00e43fc8eb6909b213446a90a50a3a484a852d20f0712484246ac37f0702486428e9216909b0154063884d06fe0dec1c088d51f2a48f4924914d2392467c1e1803d02ee0d8c82e4f958d2602bc056851d233645243df828505120c6491548d5a3da14748f5484d909a479428e8f2a909b21341128f95018e4704096838911aa41060c193aa91ab1a4c05780ad11aa0c641528848909b08947ca80c70d2602bc056884d2082465409683891baa0a14144831911a9410611288210fb13e568a091430712147489f484d844a031c3498097109a41047ca88d8a0831a4c05780ad21fa465409693ab1baa235414283189f2b08940638693015e02b418f88d506320a143df8dd5026a450246ad2230a3a489a426c68f07f62572121c11f20da)) (q (ReplayFast.packedGroup 6 0x142435b842f20d51ade034907a8a9b01a48438e21027e15322f0c05f00260dd42f090870c2304fc6e045e18ab60dd419c8163007e017c009811f02f6031402a85e120d604a43fc935921ae0f9c03186b926021eb4867806b20c91786034813f27da19ac3bf455b82c60e1402f8013023e13841ba90d1227e04fc0c2866d241e156c25d458185121efa2adc225018e44fc05780ad2326149c09487bf0d264eac1428319244510be09487788673058c1c2805f023e10bc19c81ad034a02bc01385cf0b8207e48d5442fa0d643441db87f9219e421c03883df11110ce6009866d027e058c01f805f08f2047c1ba80af004e0ce430883b70b9e172c2e083c503f2167c1618563085e449c8bc91f1241a0614062822b07be1f6a217c0c7044a075c38992e1257a4cdc35c8063085e44343509022885f37fc09483df23210ce633e84e10a4e12ea161c81f1032199c3fa85c10f9a390440e416380be07940099185218604fc8998129109101863fd866680bf10bc161833906f6079402f90690252421202fc013085e147c19c806100be04841bd806903ca047c0b1877f00260dec0f28339025219b48b4811f08be06141f18479076e461c03883350d6e45da0b1c3e300aa445c87d817b02c60f14810910b06c644920b1d1171c1e0154343816702c6408489290e900d608940af442f86720484009840186ea370219cc11f06ea004c0f2837b06fe100419c813f214210bc253858121690ce61ba80130672370420c82c2885f01a46d985e1218d0ce608f8375002607941bd837f0802117c1f180b1013e10bc21290c703ca0dec1bf8375023e004c200845f09c220d428580690ab60ce2217c835030a11e428484a5108e20cc33387f50f321144217842b0236139c3bb86ec8ab7383c23c866d0d961434423440180d211e427080b1013e375c89a90690cda04fc4238401084a199c28f87f50f32156c365c13f08f2009400c810b096e20cc13f850b0cae1144213863e8ab741642cf4401827e445c20c860d227615b4839883e867319b41ba8ee30b3d0b0e1bf837b03ca44d42849189025242a2121c2250ada206c3ed41e58026047c27083750de204fc33684b703ca18d4315847683cb0dd400986f1027e0064014835b0abe047c270866d096e114c9f693b905860f8c2ad82430d261a3c41086cb0e6a1fa419c840103c91fa60bd81851e8d100620080130de204fc00c802906ea0d6c08f84e10cda4fb425b855b10421b2c347845304860b0c2bf8769016202bc2fc88010ada1fa2400cff7019a3e023b4cfa5019a3dba0f2c4530a120f8c02a876903c91fa626e88fa8ed31a3c012801902161da414c82808ed302c40578e130afe17e2200c11f05860f8c37883750026157c09f93b909c219b49f684b708a6090c2ad86930d1e11e441086cb0e6a14241a080b1015e015449288f31252199c3fa87fb0ffa1e643be86ef08a20e4409c84270802061423b84e70cae196c3b485f90502384c0fd473588a6142427080b1015e02b402a8027097a4b7c75d8e97062e07fc0b085f71c36085c70984e710e61da476a81fb1f7e030c78c46cb85860dfc37880250026006409f810b00520dd41ad811f09c219b49f684b708a6090c28482730a9e0f8c02a86cb018a05ec39a805f0252446c894910f044a069498d870b03991cd60bd8339033612f437d87a909cd1b2e08f82c300261bc409f837509c219b49f68509096e114c12186cb06fe0f8c23c90ff24ee40e48bd8185077a1adc19a91988d970dfc1f1805500d600e405e807f0d8a1b2c380873521fe49dc8bd91630f1306141b1473580aa05ec0cd87ad0252446c11291288de3047c16187e90de21e2422f850907c61cd479e909d07863c2c79680bf05991cd6009866d023e0b0c3f4878908be06141f184790e6a20041e183bd1192429a400c0552026401480483b520224004038812900051cd61f18789030a117c02a806b017a22b41da8801213e420c84a873502523adc9e5939a900302f401c806b00aa22d4094800300c6424c40086ba916b015483f836320f91cd602a90832172425409487c90e6a3ada3c4d06f07863ff482f817b20ce3ca405e803920c601541b190608de31fa437882c306ea1c641a0811f0f12117c79485e120dd1e263f486f1023e0b0c1f183750e320d0400984790f1219b42f0906f214e061445a9013077a232686c8335217601c435bc225018e0154001931b0242017c98a856506e600440e886b6916b1bc41ba871906821784456d0bb017a00e4853805506c642623c4c3e31e7a3ca484e83b50786061479d8f0b1e6201549ac8f431e664c1498a87888fd3047c16183e306fe3ca422f87e90a1e3cb23f4d09d21223ca40c280550fd21ab40678f328d5b1ab420347e988020b368488f29030a01540f2c1e50db10b0e08f82cd0586434479c87f920d60f643f490970fb2421a444c7d9212d21360d281d48ff3428c11290b68fd301ac038900f077a433a161c72b0026047c2708375015e009c2af813f0ab64ee4161866b0d261a3c25b892d1bce4b7c74b83bd03fe087c4ae88c911b2255c43981dd048247c2359c1dd24a1143635986668a1718e43168476867312e441942cd8e56004c08f8375059a147c84d8339210d13ae056802505ca4aba19ccf3920d604a406281850a120f0c80780391b51) (q (ReplayFast.packedGroup 6 0x121c2ad4669871e18469b686ce8ab703b40b844878162027c1ba8425025e01541e183b9090e19046ed8ec91dba0e1c0388ee5096218342298ea11dd60f8400144878e563592241c0b1013e0dd4212872b1cda35920d1c3750162027c198842500be004c09784830ab617f409780c5007602bc056805500c61ae435d86c125aa130499b8737071e408c82583b30f960894126828520a20c7418882cf0582068c81544838162027c1ba8331084a4d5c02f8013025e031401d83c30772018c35c86bf0d821c0439b81990bfa031401d80550c1a120c24391df23ce08a471144878d0619fc062872b015e009c112824904024e2c0b281f7090d120e90680710905121e18e812f018a0c7c1128249090e1af48ab4487844a02bc05682031baa35b48fa4483a39a449c90291ad01ae3ba4983433180be004c09780c500760cc4231ca470dfd0cc6284805f002604bc062819a80bf004c7aa80d700be3ddc091817702364bdc37f833108c6032c7dd44638a123d540bb812303350cc67aa801300be3ddc0bb80d70246046c97b86ff0dca0dd41988fe3019a066c138c50f04e10cc6058809f084a4cdc7aa8f7701ae3e846ab872b01da02bc02a80271d8a115c78e83c307723f547f080490662118c7d887bd03ed118e03781ad0d35115e020838f817e01fa166c141106506c647a849b120d017e0098f5501da017c16681b11fca049c24485290cd20a2e0a088468363004c7aa81b102463dda0d8c1b108a60a061ba8d5c836311e402f84af0362004c02f82cd1fc63ddc0668f5502ee142406b8fa100aa066c37f92f7076637ac14282811f9106c6009805f0a123ddc1668fe3019a0e3c6ab872b06ea149c34384e10abe3f540098049059a3f8c0668f5502ee017c28480d71f4201540cd86ff0dbe4bdc07e83b308520d0c143828b08c61e8c3ce87ed0ffa06c4333881f0d3d0e3e7aa817701ae3e8405780ad00aa066c37f86fd25ee4b641d98deb050a3f24193831105820b3c0d18f66859b004c7aa805f1eee048c0768457059a3f940a086ae859b004c7aa812307ee11e4336838f0efa1fec3338847054a14647f3866d0a3e3d540bb8fa11aae1cac45782891f923eec06584830aca1a1c78e80410599120e05780ad064e0c4446b82e310dd115e20c805e83cb0af4258405f80be0af47aa81671fca114c9f1416788ae047e24184890b0e24ea02fc37508a6121c2598fe480270dd408f801300be059c0f286b70c223ce235bc3750cda18447948f2d08be1dcc09084ba83cb079402f880102ce004c1ba86108cd73dd47bd83771eed15361bb8fa486733c841bb8f1a85873ee41bb8fbe82cf017c0f28013023e0ce41618f771eea3dc43358f4708be3cb4336851f0a02178427083750dba1a1c0b3854d0d6d1b761128f470fd20f8c27080550d0a0f1439a83b725fe158c7bc8e2b0f9119ae1bb8f7a85870ce402f81e50026047c2f082c31e7204fc9dc8fd50cd63c7402280bf0e5605ec27086dd0a3e0b3434346dd8a4e19f41e8466b9eaa1cac27080af015a059c2b285271fc61a4c1ec80cd1f1a3eec0d28225122a3f241408317050a0b040ea871325b2058492a8f668acb147c36e42cd815e015401385cf0b820edc0fc8fe11f620f7c11587dd040a3eea161c11f09c2017c335867d0a4e0b0c1e285651e150b0e009813f06ea0b0c2298d5c8587047c27081e500be19ac33e852705860f142b28f1a85870dd400981e500be047c19c82cd0cda1384335867d0a4e0f8c0bd8479015e009c19785cf0b9617041e282c303f220743fcc0550ff21b6497f80bf1e311fe611287f8903b0f8c270937706e6158c39a466b823e140400981e500be0b342f086870a3e206422f866a90333d4c3eac3771eb119ae48c811f09c2142c0f2805f002617842808339059a1a1c28f8801027e1584347866b07c605ec23c83d110420f2440c8fd90faa3e447df81a5009641d240cc37506ee03349f94801a7a63cf2280c4e1016202b401480250c6a18ac33886f324b64ac423b845f0a02243a2f0c02500321914698813f02151596009866d017e01ac00981e500be0ce408f817b0de20f8c23c85e11e6e04fc7c58fb9034a010c9cb835f0ac9178608f801303ca017c19c8377017e01ac0bd82cd0de2117c1f184e106ea02bc01385e11a961c7c7df8f870a3e069434387350b9e17042b181f90fb61fe61158fac8bc30cbc1bb80bf00d60f8c0bd84e106ea02c40578055044a1b649bb83730ac615b439a821f0bc208247c88f970eff18342fc47358cee19f434085271aca4a5a378c0551ea63c3402280bf1e920d8c7a742cd859a1bc479442cd88be138433f852707c6142439a83b902ce3ccc79d80cb00e20b3239ac7350d0a02bc0138fb91f0e3c6417882e50bc207dc77347358a9a1adc79b86f1827e4ee235bc68505e2178642d850b0ac2215c1a488628a9b0b94778433980be0794009811f1f423d2c7988f9f07c6061409f83771f4a147c7b793b902c7350c38a80af00aa009c34385cf0b820f147c18f9b03f23c5402580cb1f323c2202fc01306ea01a402f8163070a0ce4851911923c239b409f8dc10a3e45ac094854d0d0e0f142add0ab2399153609f82f102ce208c8d290430412473219cc163007e017c009811f0672156c2f0851f0a9a05ec35b46cb818a10ba35bc0c50a3e) (ReplayFast.packedGroup 6 0x15de18e80af015a4e242a6c2a50621147606b93f908e911a639c8d5f016202bc05683e507c63fdc7fa8eab112615e42bb82930a0a11a431f44c98dfe1bec97b87ad05170d8408d41ab8a9a3e7a034c1fb0242017c009837506f60a2c0d584c9078645dc03483c322d2387c06b80b1013e015406386cf044a1ae496a8773231a14642129359077235948c7918702ca388c0be9150899306ac009803b0242132481780bd22b642948b344c983560a2c02f80130992147405e80c7206114761da81210bca00ec06b8055206214748ae45e58076035c36786b90bca40dc0388335260e40b22f2c6cf0e921aea264c1ab00be0dec009803b0242035c02a9033017a14748af41ab8516017c1bd8013024207ec02a81ab0dc61324062803b12920dd406b87730f8e161c9fc44c982ee031401d812101ae142428c86df1b5213243b9904e828b05dc06b81450bc91b7e06283c3129217963b9920a83570314145805f06f6004c01d812103f6035c1ba85e50a32129c25781ab09921dcc1e191da899303144a441ab83f6146428481770026035c02f81ab23b605143b941ab83f61464284817708f2004c06b805f00aa0ed436f8da9208a412481e83dd066a117c3b989170dca1bb4333926b0d364ddc3fa839f035606a43e484c90c8e1fb22f2c0c50076035c33685e48dbf01ac03890448517017c00981fb02420a2c36f85688dc705dc06280d70d9e089435c8d1d25aa4b843e3836506c2389a36fc66d018a0dd401d80d70bcb018c35c92d527f21f1a28ec06b0a3915a61bd837f0076035c02a907722da15a481c806b017a458c28ec1a50a3a3adc1ae8ef68ad3458c8b6803b00aa06941de919922f601c419a8ef70d9d14760d2806b017a3adc35c92d525c24c1c08d835f012a075a145c50906fe0a2c01d848722f50a2e15b812101ae031c01d80630d724b54970850905161b7c93b428b818e0dfc1128deb0a3a0a2c14287bf1baa458a28ec37f230246c43e381a506ca075a145c0af015a0c620fdc01301da0504145805f03f60dfc1c0851d23d6004c0928569249214a402f837f07023e5446a451d8516004c0fd812500be035c07681410ad214742f289331069179600981fb024a017c076814110120dec1c0805506c217948ec918b1c0e03140bb86fc8bcb017c1b083650516004c0fd812501da0504404838100aa0f0c2f2903b22de02f48be86cf044a1ae497087ad022e07622f2c5090076121a28ec05f07020dec91e83b5078614722b4c4e108be11bc41a451d80be004c01d838123da4174923921900d60cd436786b9260e4722145c01303f6049402f851d0516138422f846f0efe20d2145c51d03f6004c09280ed0b0e0a2a28ec0b1013e0dd428e84250bfa004c0fd812500be0dfc1bd83810dc6381c8ec85690d9e08941f2856d0d721e042f246e386ea02c404f851d27ca109228ec01303f6049402f837f06f60e041ba923b0a3a11bc27087a30cce1ff43ff87a50ec61b8a3d1c83923d600a400c835b056e0a942bf88a1249624da28ec05f03f60dfc1c0837b24760dd401480190a3a0d9422f84610cc21ff43ff87a50ec60d6c371857f126d1b8e37185168a3b004c0fd812501da0b360a0883483f7017c0fd837906fa14747ec8013024e0dd416687a3005200649ce47a381da0a2a166c1fb0026049c07684950599147600981fb0a3a017a3bfc2bd122d06c623784e10b0e06c4247849512751476093845906f2035c0768375028220d423784e10fce207c28e84ef10e63dd40bb811b0dca1bb497b933726ee1bfc3d1877e90e71c641e183c127ce200240fc8390b0e126c423480181da05a23bfc379016202bc7cf8801107e15b43bf8fde9003158c1b98007066a0e3c7eb83b91e351e8e0488833091e066a0fdc01301ae017c3d18f7d02ee07ec1eb836107ba3fcc08d8fed0dca0ed499b8fdb00920e3c1dc8f2283f71e8c00980ed028220247be805f02ee3e9c06b80b1015a01547e08225019607ec23a870108a6117c9df85050f7b14240cd47a38026048c7be479d8c5e18f414b41cf808201ac06b8177071e02fc36486c525ee1a7c3d681cf02311dce0c2845f02351d2601d87f08e6b164434a44b38412069411288030d420c74364870b1aee4bf40ea8273050a0afa217c2e51d150ffe11280c72081059e120832480bf059c8bc801302ce017c87e80d701da0ffc8b586cf0d724b546f5917f0d761aac0ef9337018e00ec07e842f232612cc8c2834300fe40d48b0930700e20ee48c844b3878601fc81a442fa2d60dd405780290032009c1fb838520ee0d6c8b0854f034a072c100820322e607dc3ab81a385ca05aa0b3c01300be00ec1ba80c5025e068c0b3809702ee446489f9127070a09c436791330d761afc36186ab0e021dc40d09119005200641ad910d0a9e069420382410395059e02f8013025e031401d83750966478489f920f01ae1b3c35c842f25aa14243e3845302ce079492044b380be004c09780c500761de4138c50904e107960f284b28dfb1b3c11287488dbf05dc21746bd89a20f3235bc0af015a0b3c188448782ee1b2a0d1c0af015a068c0bb817502f243ac8968487064e1abe1678316890f068c0bb817b2286376c009872b01da121c934855b878a05c2243cddb0e56120e1ba83318162027c9db41a380be004c19881a30906)))) (q (q (ReplayFast.packedGroup 6 0x1a404b8163039e0f5c090847901ae01540f284530952005c0bb80cd04e2046c40b893b06bb4bdc9ff84750dfe08940cf8339a53e199a00bc3d701ae02c405780551ef201c419a8f6d008e069400b9377098e4c141b983a11f02158c2d085fa83cb07ec1ba81e4851706946f141cf8242015419c828b1f4a073c7bd428b8672048402080d705163dbc0bb80bf1b52137c6c2428b808201ec1ba8055039e3dc47bc92ff044a0a2c0c28f7f0a32161c25884530fe21dbc98293591f010a2e02a804100d6035c3f8828a839f010403580d702ee02fc0e7838e8673048406b80b1015a015419c83c31e3e3c4478a807107ba0cd40bb8f19019608942bb828b08a6117c9358f25073e146425e84fe86733dec7df837502ee3fac1ee80711f4a048406b8055019608942bb84c908a6117c3de8758839f1b2499b92f70516046c04c835d039d058e04b83bd06ea07ec1da806900be00a400c816300d63c847888271102e129c1ad881506ca15fc40d4163812e0ef41da806900be004c07681631ef63dc478883d7019e0ce40c2817d1efe3d8426884eb02e10ce60208f6f044a01543ee82091ed9058e04b83bd076a01a4090801301ae017c02a817702c63c8478a8f19019a09c411281ab8992066a0b1c17700d2048400980d700be015402080bf08ae36a499b827105163e941128fbe812f01a40fd81210026035c02f805503560ce40b1809702ee15341dc83611f3e3ee478d82250196115c99b828a86c30dd41dc817701ae0154197804906c213842c3851d013202441f2828b266e0e3c9ac8f268a3b0ee40bb86131e2a3c6411280cb0a39184e0bb8055017e073c28e8f9b04524d647d5436180920cbc02a861308be0d8479281cf1f51184e0bb80d702361b9499b838f1e2a3c64792822507c615da2c1c477096115360908339012e035c28485190a9a0cbc02481770772160c04883e31b523c922c1c0550b063e6c0e78f188b0705dc06b80cb1b523c543098f248a9b05dc7cf8fb91fba0894065845f07c611d204bc09701ae0dd47b78f71044a153428c8f7f030a0f8c22f847507724bfa2a6cd3b0a9a0c9c05780ad26b20ee47c083e50d5e1b7a2a6c3b7005202c492d809f05864eda04bc0d706ea01542a6832f0e06026404b809107ca0f8c26487490eae160c7c087391efd1d5e7e287391f851d267e98fd10e7314649ac454d81ae01547cf8f751f723f1c112817701960c7c39c416380be07ec03481ab0672048400980d700aa058c2a683dd066a1c0c7cf8f751f723f1c112817701964f5a381c0d700aa01243818f6f1ee637ac372869b034a3db2381c04901ae01543818fb71f3637ac372869b034a3e1a381c1770092035c1ba805501961c0c7ce866d063e089c2bb84c908a6067c28484b08e07032c0bb80d700aa089498d92f10d3e0a240d28f888a9b0dd402a8f791f463ef47e581770196089418f82890992067c978850907ca4d647f8416380be07ec03481ab0672048400980d700aa058c7bc8fa31fae3ef40bb832f0092032c112828b0d3606947c7416388d202bc0568163064e1534374c6830cfe1a149c5457782ee032c23a416380be11a40fd806903560ce4090801306ea15dc0b19357079d1b7e7b78f711ec24bfc112866d02fa14720b1c4690672048428c851f095e058c0bb81851efd058e36f8687066a0f741ba80af004e37f42e081f90dd2058c7b78f710dba3dfa0b1c3dd02c60cd41ee8055039e1fe4792845f10391ba602a8f9f1eea073c78d46df8d020f3a2bbc3dd01ae15dc28c85651ace34ec6a18d4b0c27061422f80cb044a11d22bbc3750162027c212861302ee1b7c2bb80cb1a96359236fcd651a8608946a546139a7635922bbc37507ba11d4229845f0eb111a605780ad25ba026a19cc0b1005201c419c925b05fd0ce619c824b00e20dd4058809f07720f146ad86870aca184c2124339849601c403583750162027c69686e91e3e35941db84250587147c343424b80da01ac03780af004e092c7878f1705a20bc40fb424b80da01c40b283b91ed106ae034805f049606ac035806d067205947b583771ec906ae02f806903560b0c112866b019605dc090801301ae0154264828b08d201a4335805f0586032c0bb812107ae09c42bb819e88d301547ec832f00921b7a125c05f00d206ac16182250cd6032c0bb81210026035c02a84690bfa092c381873900de01b44078fb31ed61a441508e2f06551c0e0d58225019602bc056831d063e3f343819389062d1c0e7ec8049065e05dc0d580d700aa0a2c36fc69b034a3e42145c6e505164dd2125c05f00d206ac16182250cd6032c0bb81210026035c1bb827104960c7418f86de84970894065817700aa009c0cf86ff0e06132497b873700de01b46f5824b1f5e3d947e382010ead11a602f80690586004c23481ab044a19ac065866b02420adc0bb80d700aa203c39cc4c9033111a6034805f058607ec33580b1015e0c7418f857707ca0f5c1f183dd1fee357c39c8fcd1fea3fac234851b0bee16b4343457780d2017c16181fb0cd60c7c18e81ab044a032c0bb8121002615dc1bb82710dbf3f1c36f819a8dfb4d9c39293088dbf05dc06b80550dfe132497b806f00da0ecc7d78f650bcb0a1476345778cd60c7c0d58225019619b40bb812101ae0dd402a8fcd0aee13240cd85090a39) (q (ReplayFast.packedGroup 6 0x1a67ad8d350de603b493481411e8e04c47a4820905e2208a020c1b108ba115408f4009802e017c047800900823d1c1ba837b012a1bcc058809f276e0dfc87f40418012023c00b805f00260dd4020803b06f60dfc097809500d2025c88d9025071e184489440978de60cc2034c37506f6025437980b1013e4edc09780c506fe02c4056805500d2446c1de9145225201c41ee8335044a1b3c35c87650f5a0e7c0bd84bd0a06452a020c017011e00240208f5904e224f2020cd350de6120a004c08f002e017c0098375016202b4020834106f6012440c8f4b1e8e4d647a78f5f019608941f2809702ca0ee47a28f5701b205d400484cb097a140c7ae40979e963d3c1128f470196058c34280551e1a0f3c0af81fb1e8a1fa427584d11eb90106047801700be004c0578055004e025c7a58f4702c63d4c0a28f5907860ed47868f5700820f7419a838f0d8a13043b2839f074212f42d084eb1e8a03640ba815f029208ac16081ff1e99051600b8f4b00be004c1eb80cd1e92011c0d28f4f044a05140d58f0c828b09c41048860812f03b401d837f012e443c87f93a9018a3adc35c86bb266e44a4970911b034a08940eb835f0d4240940b290ed00da0364983409780760dd4058809f084a17f404b83c3028a43d480d80bd21ee43cc10482251dae1a820a2c37507864d640a2812f018a00ec03186b90d764b8499b838f203e063c8144145825e00ec80e91050cd2442204bd0fb222e04bc9ac912522761b3c2b686b925c24e4c885408f802e017c0098375012e05141bd808f012a00ec28c851f0a121bcc3438565078243ec89c9021018a04bc0bd8da8812b1c646eb408f86f600ec28c80af015a084404a808f048604bc0ba817902f643c4898911f059e0c9c1889113050a3752121c08f012a02bc05690fb21ea440c1e1866d0302061c80d90f721e6439c87c82cf064e0c441428dd5024212ca108c37b0076146402a821121f643d488183c307c6406c87b806b017a08949ba93370d4243ca108c12f018a00ec2848778828b025c28c80170de6017c0098d351eba1fa40a282c30486092c1088f0c84870f8c1e181651ea60ee47a2832f1eae0364265839f25a2052a108c017012e017c28c8f5d0fd20f8c7a38013008202fc0fdcf4b00aa3d3c1129375266e1a847a441458a323d743f48f471e960f041e286f0812f005c02f837500d2157c00b809706ea017c03487190de63d640098f4f1e963d240d281450d0e011c067822507ae00a400c81ab1e1a08241ad86a10a9e1b2438581ca8357058c02a81651e8a0ef406c8f571e8e0cd40ba86a482c702bc013806f00d601b47a68f0d1e8a084416881f6828b033c1eb8f4b0d1e146c7ae87e9028a158c4109396828b3d2c05880af0bf2090c7af409786ea017c00b8069002603b405780290032009c01d837f223643fc9d480c506b6153c88781a51d6e1ae435d8765266e1aac1c781cb204a08041de9129228a080c1ee833507424bec890406990320dec1bf9134802f017c00b816306f601a483b805f02c60dec1bf801700d2475c009812500aa1b8c903406980d207ec1ba8dc100d2004c0b181251012017c1bd801703f601542848519035605dc062809723b61b8c0a240978a12004c0b1812500be01a406b83e308be1dcc37688330eee025a0d5c055231a45a40c283e308be000c8bb4163802e01a40fd801301ae017c1ba816302461c44336840105020b4c28f85191efe34ec7ba8f6f0a160cbc0248f710dba0894343824b083215840d542d38026005c0b181230cd50a2e313862308ed07962fb857a82c701a4424401780d207ec23c80130682005c33681630246211c3bd8163018a004c01d81fb0cda01a4091817706ea035c25b84531ea1058e1ba8029003215bc0fd866d002e0d04034847900be004c1ba8163108e4e8c41f86470cc21fec3be8391097615a441983b51bce12e20b1c055024a3dbc7bd83c31e223dc402092ff02c5025e26e84e6802f07ec33680690026005c0918271019a05dc06b8375096e114c6ac4017812e017c03481fb00260dfc78883bd1ede0dd433684b708a6005a0e7c71303a906ae7b780550b3e158c1458f6c812f017c03481fb012e004a0b1cf6d034a089435083630d9204443f740978186010403d837f07ee0dd438c80550abe0794200866d096e3dbc7b680970a363dfc3c48f70812f00a4058925b01da149c27782d280d3004c02f81fb00d2058c04b81cf035601ec0f2c3f706ea157c1e641ab80be004c0fd8069012e058c0e783f708d207943b48f6f1f4609c40388f9b1ede05dc09080d71ab20dd47b78719024202c405780ad08a6117c7d481ab044e3e74282851b0abe1a1c3748327062d0796009805f03f601a404b8163039e035c02a81e51ef2005c038833506ca3db47b88047034a08946f141e586ea025c0fd81e50026017c0348163039e0fdc2af83cd095e129c28483d708d21c64090847901ae0d7422f8361080e01c40368fef1ed2146c0b28686880f03340d5c17701ae01540d5436180be004c06b81fb08f20484034809702c6073c1eb81e5094e12bc1ae8461019a05dc2848225046608ac1b0870503350d8602f80cd0a120f5c0098771080e0d8407686030fc21c9c1068ec510dd0d8695b866086bb03340bb850900aa205448b835d0235079602f801303f6) (ReplayFast.packedGroup 6 0xff492949299a4a090454b49258482288a1f4c3e9079d24861208320922f062c481491582c20b62488c6430ce609b42a0863e920702cc0c6928a91e7190c2e584b891d3195413382968e530b94394875f06420bcc16b817103b601ec10646e38dc61ca2471c6d10ec20c8246ec1c11192113c95048d59a0e137c65848d389be136c64841458ce600d4136814491a3192c5c148cf848207046b448c983824ba49ea88b58c323a62457ca7f0ee62d92456c6390c5e15ea449caf509b62bfa444d27d05b208dc0fc4873a4be1982430c6570c7d216e3e892ce9093032c9f8483985be02e40fc830b05ad208659f84db1681200694f86628a8f1abc4008547103b2074649481fa5c64dc240ec4db1939206e26e8ce2903315042b0480190021abe20c86ae902f094c77d480f89be137466e4809882a4fba400c5470ff3137426f8cde8fe3137457a45478b8e151a3f7c30f1e011fa61b284890cca1fec3c585708fcf07042968781a68a1da2344c52d0c8e4982308c2530c9e18822a3c7cb0a8e1a243ab45478f0232c41cc86110f022b941d2807905ca056496f835f09aa076c213863d05b208dc0fc8027251202e41878ca7196e32345a6852f1c6e19242a347df8fea1cf413b861d24c11f469a0827c8f0316443c047cb85ca056426a86390f4715841de816c8f031e8c3c0478389be30a23c0c7810ce61e0c17286b70f93137c68247838f020e94308867307321e0c172815906be1adc26a81db0c7a38dc16c87cf046e1cfc0fc802725123c041878b0b09be2dc43b98a8a8f0719cc17286b709be33f23c0c3a50c221e043c187a31a2a0b940ac92df06be135431e82d9046e07e401392891e020c3c3e4847f0922330a3e4c4df150e2db43e3c1c10e931d2492b47bd83821ed612993510cc91ece26f8c208f071e0430887830f471a3c3abc6730ead1e0e1d2807907321e0c172815906be13540ed863d1c6e0b643e784df046e1cfc0fc8027251205ac05c80ed061e09f413c81c104a6289a3c1c15925be0d7c26a863d0eb20b9416c823703f2009c94480b9061e05ac07684df0abe2da23c0c6730f020b940ac84d50c4e1a1c34784df15f51e061d2867307321e043c187a30d1e1d5e17281590ead1e8e26f8aa725be0d7c57481db08fe1e2671b8e3d24ad1e0e33982e502b2135431386870d1e137c57b47818f021e0c9b9859b15a51e0e3dc87831c6e076c1af478184ce220c172815906be0b6411b830f0eff4a24965477b8cae11b23bcc1c10a5a094c74c85568eef191c331477383821da6129827686bf0b941af475988fe1244660475789aa189c343475585be099c18382d884f74d0413d474984a64d4239cc6731cbd1cae4c3827904a62c5238fc6570af51b7636e866487d33c141f483d08e330bd49594715801223b2388c00911d107fe017803103fe02dc78246e5816602d437247058062008408546e984a609ea014c0290dd11c0e320868b0d0d1bce21d80348de34dbc33046ed8f061f7a374c0b11e09005e29a8647002d1b960ff80331e091b8e39f827c8dbf121424d8c428dbb1ecc3fa46d7806a09bc367c43d0c7d1ade3208ea28d5f1a3c29346a18c461a1a334c6411d79184e72292932699184604682f102b205b22f9c5d3195517c61b285708adf19843248aec8ad30d5c1e845658e8a09e22afd00d24ad15361ac85608a8f094c3da87ce8a3b0d641e8450b801221e2280c34925d113fe00488dc88f7123c248847b18b513ae84690df0a1e4392267c2390bed132e3258aac8993032469e44b98ce64e2a254c49f2709120e0678ed2835719240d5414f8302053a061c03d25f901fe061807e88eb0b947444469819a1f42230c0cb0f95117602e87c881f704bc07d40978316025a22ac0c725fd0ece0c6889286e301641d9432780da01c47018e0100de37dc6fa93991c1618cc315832685ff19cc013866f015e07fc01280ad25624bac379837101ba1cac014867101623c1417f83dd0e3e1c5411285010eaa141c229817d01364c846a0831a880f16fc73d40eb831603aa200c2ed26bd0e3e1ae88be86c715b40fd436182b2135a1afc15909aa18f493e435d80da01bc722433187e608e405c43278ada15ec4a842d38382083a168c88109ba21f2167c7d30e5a083200ec01d00620d6a166c12921010a0630292b50ccd09c606381fa849704bc01d8dee8487098417082d884230fc411c85b10be907ee70e939483630fcc0c68502835711fc0c7c42908cd058e32686491a45057e63885d318ed027e01c809e81d703ac2674149834a08c40ea41458c7e2484098c5470069047e3488614813f02f4779409787de4fda04ac5c10a920eac2da408f85e21a3c36b40698be202dc2f9405f80923622020c6470a5a3a743314017929a198a009c56d272100261ba801300be005c0048041070200ec1bd837f223a44dc8a483c3204e44ac05e806926b2453c2b691110d424d6c9c940698012005c02f801300820e0488e86f306fe45241bd913722560f0c81380bd0782379401d80ed00d245349348141220204bc6f7911105d6200489784b3054e1ada034c04107020dec89b837f22920f0c07684e10a4a19fc0b840418de603b469a8f5b06fa0de47ac8f5307820f0c7868f4f008201a42378f5d08aa023c48b868b0d0e3d2410482f110b5023e7ad84a10599))) (q (ReplayFast.packedGroup 6 0x5646c28cc10c4e1f2c26b816d0a8e0efc36a4e1b9d324b3a289c24124a6144c19246538382094c3294e1385ca23d40ac8e131111362627d8cc0920719243258b4e8f13137c3c4442b950210ac50d881714611e266618cb10a5e1e2470482e511ea05643aa8889169a384c6c28c8d084e121440b82ab15c91e266618e0909be0b940ac927d111206dc01381db05b223d46048a6719621e245a6830f05322b940e08d89196a4a242e381e5074a104426c8361079218bc6cc83410af60104655478999620b940ac927d03b623d41428cc112064b7c26b8c8d073212143c44e1385ca056493e81b705b20c2c96f84f9255a0792705cb5d015e34960b78d249c1338240d18d0c9c13137c0d18cb699fb33f426f8ca49c0f18649b04d899b12493a701c4dd14f501863c380609c0314bc9a346fd84461bf240bc64b102d216e224844b10b537fe0e0864924c137de330925f2651278e24c847f13c534de2e384b885530e6471b41a383460aa40148cfe83470aa40d18d06982f094c9e3495585ca00bc4aa4a7794ee137452d41a38552068c456ccdf09ba3272371c1c104a610c4329c6511a6e1da22c3c65104a634da15ac08b02e1068e0d192df09c2161c1728641087205643298db304de098427c84fb0ce6165c69282e50c8210e40ac86531b664c8c0b7c15905ca0ea40b7894c8347068c0ac82a905ca19cc6c286390c7a36e447a927d1112076c94482b503ca0e941b083f3115a1f4c3718a8d1a021f3c0e087af1d851f4e60b8d0a856b05641728d850c7a49f40ed88f503460aa4481816d09ae01ec1cc8e370fa61cb41698a8c83470aa40d182b515fd338e67184dd194137d61298deb81ee09e2154c2b90551379626f8ae493ef09044fb4de389be20826e2c4db09be2962154c2a919851b8e29785a8841f0704371820e9b13362499442a982b2190417282a90ca64c8c96f843909c213642c383a91b6625346e0c08b02d936ce339930b11110aa60ac82e51b0a18f40d18db30f960aa46604db385ca05646c2863d03460ad493e81db005205b403d88d51b66056426b839909be38dc3e9872d15ca0b4c5334db389be329a0d1c2e502b2361431e8889003e110415981a29b4f18f41548d689b131cb43e1416f820a022c0b74d6982b20b946b44d8582b20b9426c8e73074a1f2c2824d6d82b20b941308d6991ea330448184d71ac30efc0b64d5d99ca13746514d5984a635060e0936087470e8c3024d3d8482494c39a832087eb137c1fa4c5585ca3154444479b83821e6a221c673111249f4017803308864c32692c16b02da0136026810a84971924125449d893a313a39ac6b10ec100a62c9802905561cd2682c43b0c7d33760b082828e6b164c39a4cc389b6137c6494cc1a4fa3ad416c4c638482180a62ac01f005e068a60bc5d31a012d7618c928a95f71fec3c5857295af050c0b549f7832e0c924abc241100124ee1a985608dbf24ec275451d8922125424c89c889c74ae433143e989ba137c5ae40298b2a1cd44ab92ad0c86172c702802909c61fe496f84391a9a13ec26c842507520fa436f83090e2a02e21f4c5cb01161472010c5cb0042022c1ac83e892af05643fc481d8fe22b92407c80f196d1fe63fc881c9277124c24b8c62926f327424d8c509237327424f89de922b2dc42478b389223124424a8c648a1b1434228483190622ff236fc2e505b20b6c011826d0dbd068e08581a29063126c5f4456f96821254597455d89be137460b44eb93ee273424789dc8053172c01484eb05ca05643e585050aba0e9426c862f07e618e42bd835508f6109c1a084e110622bfc2b784df15c515be2b787f316062b4c57687a1253520c623d8831114332dc26f8d0c9063199c3fa87f30e7a1e643d0816b01da09e4228861918a2323494c8caa900b30545fc929b18711f2e05389028abb0fac1d283c889d7172c3e5836089c701cc03c809d01564c921fac4db15ad092e29a85d30fd105160048830805313f4014835508f612c41ac835311e60b940a285910d2a2bfc18e84e32392092c194921907ea47b44028631122a4172125caff09c61a5427e90e50652092c916414580520d641a98735126e051466183f5a4ea157432186730c7e09bc15b810a804701d40118a7e828b0b9499e89370c86172c39a8e0509fa00a41ac835506a623cc2ae832902d605c40a88085077a0f0c0a286310cba15e416b83f503ca1b7a0a2c55d09fa12c4488814512ae228427f800908f60adc48d84ea828b24444ab802508860512488c02f0886244249cc94d05ad079601381b903de02e20a2c6431222051493c80af03c924de14f87348dbf2bec4ab447b926e11ec36f8cb6926f24dc6408c9b0912311a49bcd0d08fe125462a491b81ee20c239ac73511e523d603a802b111100a62ca8028914324ec47a891b1272228449b842b04a6005a29fc64b0c8e2e02014c4fd1982172c29f85cb07d201cc045808519ba02c40148425079114fe29f856099bb20644ab4cc38afe1972660c5cb05ca190c33985471aca0f2248bc0a7122d316e29a85d30b512cfe32586491545138e57a84e315d92bee05781f894ff0b6416d80771299291e03a807705b5255e172894d006a25560aa8888929b09b4137803484973fe48cf824b2431252e8b2831f235d25263258649163d24ce46b886e925b) (q (ReplayFast.packedGroup 6 0x296626e86a98d522bba4f1cadf12ab29843e38b46929700a4497c68f0c8a34da266c4dd19e90aa62668037055224bc394879b0a5e0f2c3f8492f996224a653389178a5e0f2c57248e989ba29f246ec4dd15e11ca626e8aef11ba29ea1e5c1c100c10aa601b84cd0552137460f8cf50e5a137454084dd07960a645b343cb848214bc26e864b24ae37dc495892f0fea1fec3ff87f7103e0a0439481c303761ac43b18347088a041c30181670fda27cc2ea85d7019a064412e86a4855332c45338299181232d45a6824105ca192c92b88e9103e0a043fa87f705e60d041fb87cd0e520b6416b816103b60aa41e548e9a53e495a471c8e902d9133601b82e502b20b6493e823703b600a43de84f306c205b41cc807b0cce1fd43e68e3715321c9c1068d27048230f220fc4ad083d00de01b84cd11c5240e65b802905764bca480c4a32621238e01488e311eb0aec97a48e98d0e0f1429348e38c5218f401482e50ce6238c349868725ea13e617284f884df0984137863d05ca056469284d891c7099c1308b0b196e22d42c3852f1a5122d6133826104de18f401482e502b239cc26c84f300f2382a2c3c4dd197a10a42c3465195e6137457144cd8052194415d872d00520aec13082510b3a22bc3f884dd099922be57293610382299a328c651196222bc456c4dd19e520e626e8aee8ca300a4133826104a222d441c84dd0ca222b4266ca81038213346304651915a14bc5738aa515a210a432892c926e522d613382610886299a2f8c5d30be11b8e2978c430dc62cb2457c02910730b9433987030c7a13e60ac8d6109b1110e5728d5916990aee27792de806f110c01b82ba894b2a6c0e08b0685770aec65b8e1325e50aee65b82af89ba13e467b403792aa0b9447a80290ce61c0c34584a5006e0abc15d85250a5213d420d83c502e2042c00f801910720796184832a836f23d4444927d036e079201bc8af09f200a434584a50ce60b946dc870312aa142415988ad0a520fdc1e28171006e1e6e26e8a80806f03b426e82bd021600dc3cd8cf51a7a09048958fc122fa060c365479b95821e6c5f648af80521a2c252867305ca36e429483f714ce22bc60488b5129522be65a8d3d181113361a48e1a8887110c26647af85ca245a266c4cd06164bd2266c4cd195e30ec26e8cf10f4e24a454b82e502b20b6493e82f303b605b403d88e304191e9e2e380290d1e0b940ac8757004e2222266c02912c232dc266868f0b8e1d5c979477f87de2df23abc2e502b21d5c16c927d251213c42798f00899b2a7c6208d2b04824bcc167c02905ca056416c927d03b608dc3de84f306c205b41cc807b059e38da221c44305460c2c266872d99e61374658465589c2149a266c4cd09ba299c6468b4d086219443bf82af15c913365b38cbf1502324c32884290efe0abc57a44438f5e137465884dd00520b94339870311fa1a2c6dc864111ea30245338c8d121632d41208431115e2d3432a88e9061a0c3c22181a30286149c27088b526521ee43e187bb0f4e1cb43f084cd267e493a457c6510efe22ba3d7c02905ca19cc38188fd1b7232fc6798a811926307c67a8429048222b4630834926e61f043d7879708a203b439448fd85ca05646b482d911a70c34468c30f0f7912be3458ec1095e141c2078528916b0704457c2b315c922b634584ab26210296052850686170b940ac82d906120c2c3dec2e511ea00a40ac88892512009c05c83a509e20d822c3cb650b0e22ba1fac4130101068e20d840f017100a60d1802919fe137c0d18029194d09ee2428c8283470fd468383f5115a1ef445a8e0907ea068c133825111a207047008b410892112c13d48d1834618f40ac84d91b0a4c8c31888b508f239cc9dd8e0907ea05bc53448b58f7a38241fa81a304ce2a340e0874916e51ef61fa81a304c22bfa354cb610f8e29ea1fac3f5034618f470486a9093e12444ec890111fa234c0ac816f09b11aa60d182671c120fd446886a909be2d1c3de8a6084f7070413d92ce87eb0fd46614789944a137451043f582b2068c31e84d907ea4b7c9918e090c621aa43c48479093e12449dd816f13bd1e2613387890f6b137c53347898382137c3a48b4c8d53068c1308de487eb0fd40d1863d1b0a382429782670d52362426d8a58885710ac53346a989b6240c70e87b487eb068c31e8d8504c20fd22a2c8b50aa50efe32b863f0263151409841a38f12341c35481a3077e38243c48e13056e278a0d1c6a9077e384c6c284271c121e240ac87550a5e068c40b8b72877f1e2445681a304e6056427c8c55054a0efa60bc15905b113e627c86d494d3296c24c897093c7278c640848d13a5068e0d18e090f12327457f8499056227e20d1c1a3097a1aa63c488ac83471e2435481a31a0d1aa63c482e515fe337c32281590872384c16c8db3052a1b520d1c52f1c121e240d182e5193a2bfc66f8cc702b2192416c927d05060bcc0ed80ed020e0aac14c89f9096a19946158b7319821fd43f987fd256604543e587bb0f9a1e843778195229a44440d58139223a4dcc71b85a907be15b4354939280c301842a947b583821ed46f14a5994b228945348429102d1dfe0e0852f182d13e6172815925be0b6444484fb09f20c34013877e9c3b12142488c7e9b1312142488a568dab0b940ac8d8925bd0efe0d182e50ce6) (ReplayFast.packedGroup 6 0x20e641c8911922224da48ac08d0799232648a8b4a906320c45fb8c07091e30a2418c831092a12445f7483998fa32dc2478d0c8fdf12545ce479b85ea26b2371c0cd1e5d0c2e5a68bb724a23022072c0e501ce18fa184c18b02d90abe12a825316250a7622084d484df125457242438c8e334a10dc5c303da0bc410d41e5861236f20dbc037036e090c01484790d2614943d7852908264cec172826f092a13fc0f281a284df00a423c86930a4a1ebc294933b05ca0cac209830911da068a121c029006e06dc12182bb05724bd2121c02908f21a4c29287af0a52103c172850702b20c2c0b68629078a12e20dbc03708f200a49bc803708f209bc14e82430dc600dc1378243036e32c41578479053a1fbc41c42af88f232c424c829d053613744f8424384de00dc0db824314ce11e414e879a848711e414e8243055e1fc43f7c44911910b3e26e8c1e855f11e414e829b115d090e14c852f15ca07047039260836f090c13781b704ce0a9c157424384de0a9c65b41b7806e11e4137829d005206dc16786e304864afc2c384af08260fd46f8867d0f5e141c1f783c906821fbc46488388fdf232456f42cf806e09bc0db8479053a0b3c3f788d794ce11fc53a47ef8fde137423f8cbe8fdf14bc5728dff19190b3e01b826f08f20a7416782a719ee137453242cf84de00dc12182ce8b0f161c23f849913cd0a76133802905ca056414e928924fa222416c840f004e1fba167c479196e4bcc133802905ca0564167829d251249f416c88d7081e1fba0dbc29b036e122e245847f093227b23bfc48d13b5122e4ef848d19190a76172815924fa222424581ef0f79090e153826e836f11e414e8cb7036e0a7497941b784ce00a417281590efe090c944840f061e06da3bfc26702b2090c245830d0f790ede3bf83cc84df00dc1db826f08851b8e7018a6088871e6c533426f88f209ba1dbc6e3076e00dc23c826f08861cb2481c4131be1110e4818443092a2b4c6ac8b3a84df00a4172867302b205b413783c507721e9c1b0862724d1240e0148479082609bc22184dd16ce356457a48fd9306128456648f58892207a457c49909ba27ca42dc85b092a12644b5485b949a12844b646e3876e00dc37182b10f971f2c24a8499139d1f2e62887578942277a371c029006e0edc37182bb04c20b9423c84130a4624043d7867d19820ac43ab8cb10932282a3abc4130f9612643ab84dd13211f2e5a684130eaf192c40f8341050605841e846e3805211e44f184130562194e32986e3092a12844e846e38ca6314424c89c48ca711fc2448c508ca3194423f849912dd194652b848d12d9161e643848d13b113e652b8489149912be257849508fe3162257cc4b0912321a218cbe909122fea215c42b092a11fc629442b98fe122462243b7806e240c215802911ea11e401482e50ce612bc1db867d0cf609bc9348a590c7a39ca1dbc4af00520b94339843108261c4427c863d0c521e9c1db868689f300a447e8756895f34a429786510b0e32da137c2e502b2122c660863d0f4e01e45ae80af04dd122e01482e50f96148a218c4790a5200a2215c42b0052240c01b843114c2122c15d8e02891710ac01b890308622984537859d08fa2942218c02908620aec3cd8a151442094c457443180521a2c218859d14ce29cc76087af095d10c601482e50ce61c0c6b4863d09f110ae0148903006e10ac15d8431115a00a415d87f10382216a218c443196110ae014868b05ca19cc3818903006e10c4215859d13d63b043d784af1b4e13e2215c4310b3a10ac1288d4115a611f4576442b88621674014868b05ca19cc3818641085623f40a884af09ba318423e849713c110c6658843104a2350457244318b3a32c4014868b05ca19cc3818641085623f40a88c9315ca12bc29786e3191a10c42458653131927ae53489e708fa272a481c037144a27ac159890293d711e44f582b113b9296601482e50ce605646b4816d24d20ee41b049eb8052278c20782610c8a0b9433987030d1635b4215852502a2141a4eec9dd14b227aa539ca7312de11f44b54a73892e12045274a69892e120462c4a59892e120462e49dd991627742458c4e93d7273423e89ea944b00dc23c80290826278c15988f493c7098401482e50a52148c33e87af1982056428383ef19ba0f324aaca6514e612044bd45598ab209da494d1351ea60dfc8994917964e26f408a8c1091c70dec09c48b58c962e1a2d3c1db0b4d1e9e0ac84d88e53082404f45a7873216aa215c02905ca19cc66087cb11c50f2e29785a68553104c1cb403785520a7c215802905521a4c01b82e50ce60f2c4f187290c7a18a434384f914b11ca64f1830b14b11aa629f8660885719cc01482a90d260b943d386290d0e099c130863d0a5e00dc27c86a90e5210aa3d3c2a907960c2c01b829f0d521e6c185829f0d521ca626e8b670f8e2bd2354c52f08562d343e38ae487970aac154c0370552098413383cb116a1aa439484dd12a91ca626e8ade87970f2c154826704c2094401b8729122e13743d349179a8213742978a250c96205c222881e8f4f14bc552864b24ae207c3fa84450fd91ca645a82a887970aa401b826112510aa61548037079632c44a587a70e510f2e15489170f4e1e6c48b84dd006e0aa43d3894b0a5e0f2c57a49178552252c5338917006d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c8411d900b033f05e418f8511033d3d160bd93009d9f0c7c0cf4e2b87c6403a568d0011e16402480287bf0b020a148058ad10765003e2b68e2b001e0dca28ec51d1d9d3cfe7938f0a9e7b3ff479dc17720013cce14481d49e5f170470b4f2d86fe3c2a1ecc17b07b13cae1ed823526353ca60648f0a9e4b0ddc6d64f1f9e16403c792900b03123ffc036818d202e3ff478f900502e60f8c22f800320113c967fe8f251e4f04a48004f25a00a0a241189001018a375480142cd859a4002790c0c71e153c7e6d390009e3b03246794da782523ff25cfc2230406369c5cf936687b30f6498b4f1b82f2089c3d64f19842218340694315862a07626ecc0c900cd0db61018248802715b41f293151aee0db400a801293a7033c119837f06c515e610187b68a3b00040068dd889d715e4999449d893a3f6c1bf923a893b0ddc1bd8ff289371274275851d0942126c4e945c98b923bca78bcc3917be0bd45c04f1596f630d417a8bd89e27292c51882f514811e6e4cd879b13813c4692b8b7a92e32a7c546849114cd1f5e06287d6892725c4249411d82520472386c1470e193b5e76b8efc9e1f2a9c51381c116d133fe26f8cfe9e1b140c99c80b89e132d345db82f518112f065e08b5b05ea3052782c07900ee360a749c2411c011ce692b928d24a111762e78738840f099c4f842059e0a081478982031e31081610282071f0d0b9e34882e6829f01dc03a82e11d25053622e814d029d3c1678b8f8504123eb22b2d371103e1f0c30c85649df721cc9b84ef780ee01e46ca4ef385da085a778c67b094e14a2583c3a7079116de11d85b6941b19043228b07141a32ca776c37f1c953ba61d385b49dcf15ec2cf4ed786fe3b92769c0c9018e3aa2760c1a5035e09da74ec64b25ae1da23aac61d04ed04ce0ac8754824f112c74e89df024e04cc69a4ebd83824f1275dc233044a3aca75ac1a51d5708940eb4ea3809e05c274ec47901da050274cc18302352bc63258af093eb124424c89f493cb12644f24a0d81ee2832745c25503ba0b22271c5350ba6138a744c1c10a8939ee0638eb68d9f1b3c01a4361875a0d8272fc3f307de385a4f5c18b13d529265248c3703ba2e4a0c0c17d02ea0604881480380ae200a713c0c70196033c7bd480380b201747aa402b863e089c4014027806600ac013801f05ca24e26d3cda71d6d388e33886869c3b4dcc24a88729c370fcc2fb4e138e264cdc11e4e0b88320f22704c23103b10d8e1f283629c0f02f40334e0382f2033436c4e01a4a20bd43ad4dff8c3e119a3f5c3e50fd537f662986048bef08ec2fb4de39bc604d4094912a9bc73d3c0958fc09b7b03740a54463a61a07da0d0c463034136e63b8840280cb05dc09480649b4f4e1c1234d85866a0f741b64cdf84b20b1a571ccdf15c63cca34cc1a704061a626b6c5c70b823bb23f2c06f0446080c3f24d6985e2170c3814d618d1614a228ac0cd0a291f6e715836d001f003c00a87da998f16fc6634d2580b2016c1484d1fa5ee1a7c219811a8fbf03dc9d645458fbe185c2a247df8fbe198a35bc6710d6d25c668f8971092225b2249ca651516124c4bd4d1f893e126452d49558ca22552683c66f0b8219a2269c3b109a509c611282709a0b308426f8bfe83cf07cc0f3802899e7015c9be4cf187ba0cd41b544cf8b62133a66fc12f0252419a663c53d0b6d330e0638066997f192495342f785ee0c8265ec65f096932760e9857299370564645c2e505b1320612a82c68b5b1ff49544199816202bc2d685f480cb03140cc8d1f00c931fe4858c5589be24f2629d2b50cc5312e12a8620988f00f42644c4588a612d2621c3e309d130ee77b80669853117c0948f38851b096417a828c845b06941168148890708a42414b6182462d825f6c08d1bf92f8e3498526973b17049b544b3817a12ca5bec05b27952d960ba92948fd715b43f5801296c305dc08d4b5d8e2e1afc031800503ad2ce65348028965f0bc43814b2785d60caa579c5cf24cd2bc672a8662816b013c0288168816702cc05a85f680e701cc03c83ce95df01d403c84d88d9f09a4367402385ca01d403b80a7015236fc0114ae799b631f423e8cb695c704bc0918f4e95bf30e429a8c3c8a8315040dc4ad185d605c2464cc5109ba3182052c0a511912a96028810a939327246204a9b806a055453f42438cb634120b1c1630485082e0ee820a886310c423f849517d529ee2778eba94e74dfc2d44a698ce60b947434a5984060c82512c4a70a4b13bc29249f180ea01dc93e49e180f227824f5c18d05b1279e1f58504853b0bd4556407f82ae0a72022c04500fd278e0c492ae805f0bfc0b6817100ea00bc07192e500a2026c4f0c33b006927462b7908d1e7e04a4838411b81ae046a4e1c9a30922267a2b7c56f1eb604bc880456f824604947be402f806600bc33892af258e02d492d809a814b15bc24d89c28143028405245fb847617ea36fc6df153d27265f382f5171127167df920706f6483a4e1cb2d165e124459c47838f06301a4d6c2f517c51b8e26f8c648a1f05ec28786e292df2e640ee8c3c926f48048d9820323ed1b7e69481dd17cd1b3e32d86ce84d7040c01a426384c6099401a426984d209ac01a44eb89d6270c24f8c4689d7126424889c88007016c001449d8dbe13ac24e8c9a887b196c21e826b0c7d) (ReplayFast.packedGroup 6 0x4a343304e498c9609649514e178bde385a3afc3230eba1d7c39e87f71cc10a7614e8ab899bf0bd466f4e3b84aa4d82717c223100d383e3258b5a93cf0b2c4f34e0b84623cca08ec177023900be339802e9c0f0f749f54dfb87ae3c926eac5c71c1535a63378d689b7f00e470344cf87e2133a0ccc5c70331008e016802282c7197c0b14a9b85ca2a6a0b7c07902dd277632487e88cf3030476d402f8cf200ba292c67f0a49008e00d80228ca7194c4ee4db78d264dea304c05903064d0a24ec1891e010e0e1c1849d07020df41bc8fd8870718246db838707063f8a6dbd23307123f52304c6092469360e2e5841306aa0f226b6c23f0bb6180a629c16507992b5e17a897093cf117401449e3822a37524b8c259251d240620983c8919b4adc331475581da2b5a35ec1210e09044e089810f0d491a4632188cc8b5b1e5c2d6460993ce4902303c35b009e0f322a9c3fd2499123e6918d2b0ba634a2202c06b00ae02f472443cf8b7616d411c85f8865301441ad431783ea06e2183c2e502b22222165c5c1097104d62df8134854309643f641b189be06c4526859d0a1225c2149c64718a618020d8c48f14cd068e1eb840481d707043dd873d0eaa154a050c7d70c723a0a04bc6e11b0501d611d818d1e1601d47078dbf012e3c6411d818d1e160c5c97781592589025e07586810c8a383c6df823b031a3c2c18b82eb02e2038c03a83f30142068c04b8db7079e38bc1508aa48347190c33d86810c8a068c4808ef10e0a0f42050c075031a0ca405081a30d7903ae7078dbf04760634785831701d60c6c0ac81b11ada1e7a075ce0f1b7e08ec0c68f0b062e0bac0b892e507e60c1c07582cb06521a4c71d86870cb21824149863e859708ec0c68f0b062e0bac0b892e505961a4430342cb84760634785831705d605c4071830713c613bc0758e0f1b7e4b940a182f30ba2367470d8dfb09d609443eb81db01a60fdc6858bd11cd60b2a5e8cbb709be2f4a5dacbb509be2f42735d3310ea1342665984df1a11342e68584df1969383e63f831705d605c434985f71b3a38ec3068e0f027e14a22fbc58b0e290c5e11d818d1e160ecc18b82e502aa05c42fb80191cd60a640854e6b854a0eca71dc3f31b3a39ac2fd45f784760634785831702b206c41f9850705ca05c40aa80750bee36742fd868f1c762e7c2de86451de22a941e846099bf6182406945f79b7e35b411d818d1e160c5c0ac81b107660b940b882d502aa099c03a85f70a8616ec0d183d100a206e44f04f1f82ee066a2fbc23b031a3c2c18b8159036236fc1f980750bee3c6671d80d29e1705b498e93e89b7f063411d83f31b323c0403a931d1b7d156612a85588e0b0144382835a8263042408181309b4301446d04ec7809e36823cfc6930f3d3ac617a8bf88beb17d41eb93bc8de7077462d40e781ce1bca3cac5a90f2a0b1248ace65122939ae3478b9e843b16ec1de821c9c571704a0045c3806607dc0fe823901290b8e2a587d683db170c0f682e3043938262e38e869ba704242174b9f8cde3ac22f4c5eb0bd10fe60768ec483c3192c5b381e1054a27ca0f0cdd30c8e33b42c58b9f19d2185c63081e107f1375633381370dde1ff26e9c4991925369e24a8c92973f191c2bf8cec96fb104c1e84ad183164aba4f3c49d070a3f920cec66f1c360672132c2ed04ca040c14146d38da609da4e9c5d30c0124562e6856090130d04404481184a61f7c3fa9258865306342824295852a0ca418c47d7875a373a38ec5cf12291bae1758e6a88b7032c22d45e585120dc49618e08859b172c38141fb819a374a005d00500160894804400b8016403c7fe83e507c640645689016801740147fe8f0b0bca1afc380800b063a4004049c1770fad002e7858f1f2006069400580bb01460b342f286b925c2075414281fb0e3a40245cf900703ae3ff40498ec716fa05f47ff45e5a0063c2c01e8ffd001602ec793806281273ff400580bb1e1601bc0368093200e3ffc2f286ea859b40147fe900b0306002c05d82cd1e1507ee79f8ffc833f12142488bfa801f00fc1c28dd88017403c79e819f2026003c0059018801f3c2c80490051ffa067c80982251e423c7c1b183e5001e0e04229845f202a405c28c89e6833f402480282251e163c8478f89d3033e0dfc1eb901903f6158c6d3900700ee08e405c8ffd1e76375403888112022166c1084dd580ae1eb498d8cf3073a1ae46bb8005271a04540ea4da79e7a40140d6806f07ae3c2c1bf9009044a3c8402b87ad26360e7435c8d77271a075408a8ffc8d97088c1b645f586fe3762288c70f0d81116e114931a84330f5c1bb8218833f403c8029003033e40644e98f0a833f08941f8901107e6405c79680711e520f4c785803d19e605ec80041358a7a1582005d009026a40147859003007a089405190011e4218341f6819f201e1444005856300ce17d435c85a10e3a3b7c7fe90070fb23c64038901080170894790851106ca3ff409487d91d6e002c22d4511834a089479081d725c21ae46d38eb6833f38ac80b8ad11ff904d6802900920023c843068f1f00b608947859003034a1b2c80a81351baa3adc14286b90d7e1c74970870103ae14440cf8563201636745cf9017200e3d1410890108d9700f4800860d07da0e5421285090a32405c0bd86cb1ff9067e09a819e8a23)) (q (ReplayFast.packedGroup 6 0x1c541c983a2801b1c541ca83a280171c541d183950746000400587150946142425585f708f2002446c8011024606440948fa10122117c48988f10b5a0032048c001002204a445980250746048c7988f830032042c9dc8fa50bc223640ca800b0a1202442fb82ff07463ea428d86871f4606647d58fa10a12002420187910f264c543b587370eda026410c83bb1f3d02667d084ab0e2a0e8c23c80090c8e19943fa83930f9a3e7c7cd832f00960d3c11485ff0d9638dc2f140919f42002420187910f1e4c549358cf11c0e045426e8299113101f611f890680230e8c000800b0a1200247b7916d188e456a006c4dd09ce1eac98a8dad06d610b4228400b801600341eb8fa1025245aa006cfa5025245b2005c519001604a48b583e322e1002e7d483e31f4100061d188d9000244640088197127a002c1f183d7223e146488d400b80023d2c00488d900220654459802507461c540cb893d025e418c882803d00ce1b0c3b886bb0d5600640858273032212ac23c800b0c8e19943fd86b10826446c2048d6d19e644540068241038d004600090f48017000487a85f700023d2c88c88d909561c541d184790012065c0ca8191127a128c48988fb220a04b43248429007a1fcc26e80670f421ae423287a91885000646c84ab0e2a17dc1d18479000201f40058197127a128c48988fb025a192421487f30f4206ac1f18464801701f40488099001617dc00088d90956197c1d184791166002405887f50ffa1cf437781370076019c35c86bb25c2077c0ec81d7050a4c3c00881a5035e0afc4608769264e0bbc13080ff05e6305c26e891e816317dc25583a308f222cc012801924ae22a414c88fb0216221c07b905e80fb002c000800900fa43f413890f680fb236425587150bee0e8c23c8009032e06540c8893d0a3a128c118822512264a7c096400b8002236425587150bee0e8c23c8f551e8e065c49e84a3122623ec096864908521fcc3d0846507c63d54000800911b206540c887db044a3d3a000c7150bee02c405780011eaa15b47af859b0bf100061d1871511b213240cb893d03220654097800100fa00f488684a3001501f61d18715127a128c00480670d761b0c355877100fa002c4598025003241ac085910d04e64bf203ec715074624f425184ab08f2236432386650ff61ac40048413001644fc1ed8c630815002e1b4891880030e8c38a84ab08f2236432386650ffe1d8c3fd86b10cbe22cc00480250032000427480670d761b0c99b86ab0ee201f4285800b2046042c2b6827301860e5463184092049142e03584b319e608c4190407d89560e8c23c88d90c8e19943fd86b10e2a0024886901d0ada01f44238c63081113a601e8039203900061d184ab08f2236432386650ffe1d8c3fa87990f76142c2b384e9000200f401f855510aa1c541d18479001201541ce859511ee10a422844e987461c5449e84a3095611e432386650fe61e8400480670d721ea44318cf31026205426e842909d21192431c3a3095611e446c86470cca1ffc3b18855846208941904847872a443a285c00920d6058488690eb007a01b46798225224d132687e83a3095611e432386650ffa1bbc09d8137007612ac32f8715074622cc0048395072643fc87d83d7065e17d422984b50a121322255c715074612ac4b0431f9e86166c5718d9d063e3cd21d1c0090746253c2c588ec8747239c43188b311b2142c42a8847128a166c296895b1e9a21bc49983a290ab167428543a39eba378c1d1875d07ee1eec73483968a17239c43180090e22239415982a70a16225412993c503822152473c8630b2a164c388486392ba250447388630012191c33187ff0ec622cc0a28f5d10ab3d3442a486392ba22cc4318f618b2a20ea431c5950c8e25744a088e70cc61ffc3b18f5d1e9a218a7aec8d91e7f09046f1816692832574004859b0b222392473c00911ce16544a0495d9e7e3d744ae4a5985ea29649284f5d8012166c4764f598b8e4c4a7a8c41318fd3cfe2fe854f0cbe158c2cf87770fea1eec296855106820aa463f48b3854a22ca483c6470ba62332459c00911da0af479f89071e7e22cc7a882b10c9621ec7abc6630fea1cf47a9c3f925213d461588f3f10ae22cc32585950cc61fd443d80eb11ed3d36178808d0b9e087a7a4c13f1d893cfe79f82bd12c13cfe79f88b30c96050407681070cc61fd439e929111193d1602088869cb711fc72d4f3f895a315279ec261182d3cee14492b2895712ac63f4afb8a5a2bea799c34108a13cb631e8f251b1307d493e44638b6a16ec11c846294d717541fd860094b73624535847f14b53ca667c81dd1791148633d85209e4f4bb46274e0f8c92383a367c2430d9d3c96220843f00693c862e78b7c830305dc0c0818522a914560bb85149e170f6c2ff84089c2f385c1e7419d833a026a2d4c6630fea1f3446682030b511a6632385d30eee138c34488cd0ff61a6435880cf0c01138e32384e29c7b191c4664b59835a08ac0f1477f824a1012198c47f0efd01de03b833095db4aa471e8c5a88e310e4238499995da11fc57243af875e3c2a240cf210902266423f898e8903120424c8b589e43263459e848d16953c66189894d19813c2e27884d687df062c1f792b10062496a778c3ad1e5d3b6e2e88e2a8de30c94378875d1cd718649d64e619c8a) (q (ReplayFast.packedGroup 6 0x39cc0f48f2481e705e44668dfd046a0f6c066867480130004084826a8003002415c8000815f0dec8eb40ad8a6a17c204cc6930a51009624689e280330d04771400980323d44004401980320aac000401992c200240008019053e21d432586630fe61e8404c82b7104e21ec0128c5481330e5c1a085950b163d14441402580021a4c3258479094621ec43f8429022a195423240198132000415b829f004a00640858899000202bc05684df09ba24f444f8693275e0c6c593409992c2002404c85950b160e5c1a0864b0cc61fd439e87bb04a600047a682b701e61dcc9ec886481e703ec47b40998012258404c864b0cc61fd423c873d072603cc47b87731e9a215a079c64b0cc61fd42c5859b0e7a094c00093ef056e03cc07dcdeb107503ce3258001063a1dcc4368865104603dc26e92a710ba1a64940886681331654004c7110002002427f82b7053e0aac0a2889510f2126432580f71022137495388df11c222dc15d8c7e80ab03dc95340118222061c993400b8b8e0b9a003c37b2325000645983a308f217dc38a84ab000220fc32386650fea1eec0038835001620cc2148011104e01543f682751d863d8202ac8b3000217dc41f87150a5a3d82008c0011166001c41a88330852002c07684ab074611e446c85f7107e191c33287ff0ec61fcc3a387f50e9a002405780ad04e60a64217882910560c4414682f50542337c191856701f63f22007c14319bd002e45980011066002c1778645000222cc003883509560e8c23c88d90bee20fc32386650ff61ac43fa87990cbe1c5417f842909ba12d422888370682104c9f792811c12208c4208843001b174c631400b800222cc003883509560e8c23c85f7107e191c33287f50f321cf438a80af015a31fc4138833197e09e421484dd1056094422888370682104c9f792810f79001e45980010e2a0e8c25193a0800312ac38a85f7074611e405780ad0002001c251800f0fea1cf40068123002223c426e890f00aa0bbc14c800b04c20c6460b400b8e2a0e8c00384a30bee0044489800b08f212ac46c800f0fea1cf40068001024623c426e890f00aa0a6444e81d3050e0a240868647025206440ca87ff0ec61d3400480af015a22ec1889251058e3f24190814b0ada159c37a86f91f121fb498a873706da10b4024829280ab22cc012801910fe042c4c393af117500464858001022a03cc0cc85f70e2a0e8c00384a300220bbc23c800d024610a425588d9001e1fd43cc84510682026408781290bc21ffc3b1800b05fe015414c812d0d120d1c20993ef1c1208b44288ed5064103ce255864908520e8c23c85f711b21c5400384a3001e1fcc00587f50f3200040068123066e114409488b30012009400c810b1e7230a419787eb063e3d0204cc001022a003409183a308f217dc2558715000e128c00787f50f320264079842908a20d2c09b8595110504de38a812d8532165445240f391320a6443d4099800200340948123074611e42fb84ab0e2a001c251800f0fea1cf44598025003209cc13e810b00960e4c79b400d874611e42fb84ab0e2a001c251800f0ffa1bbc3fa873d0002003408a809911320a6443d812d01e604f401e827c825b002c46c83a308f217dc2558715000e128c00787ff0ec60264000800d022a226414c887b06461fd439e8ec11c164b8435c8713064a204c47d810f0012015466181cc81330004006810f022a12ac32483a308f217dc46c8715000e128c00787ff0ec61ff437787f50f321fcc005800900aa10a404c812501ea04b40088137066e382c3898199039b1a6c1b38f7683330a6440641378bee1c541d180070946236423c84ab1caa003a096c8d900120e8c23c84ab001617dc38a80070946003c3f987f50f321ff437787ff0ec600340008115013203dc44640b185ca11aa04cc649013204f2006c3a308f217dc25588d90e2a001c251800f0fea1cf4478800d10fe03dc26e898704f21d7c48788bb04a20bcc64d40999cb610a4118833708a20754192803f01234b8435c8cc28023244c14c93a4801f199409686471225001e38a83a3072a12ac00388b3197a0e8a006c00b000212ac1d1847911b20a6479d889c800f003446c893d032e1c541d1800707263dd2003c453001a236449e81970012004400787070d564b4c35d8dbf000e464c8c4903919e20ef48cc400788a600246ec8007007a4584024c3d706d5004600081250746114c46c893d032e22cc00584ab08f2002402a8025003209cc085875f0de2137c843908b030608c4713881307ae0e72007c453001a236449e8197001600240078011002a00140d285f522c5004649e88d9032e0034008871507460e4c8af4011927a003425585f7007a073402093b0801f1c541d183932309003646c893d032e002c00084ab074611e433387ff0ec600347bb9193001e1ae49709161034a382c191400d874611e446c84ab0cce1ff437787f50e7a24f40cb88b30016000432f832f001a3dec09e80d7009231146fd876f09be077c02a881301fe3b0434d400d916612ac32f83a3096a00fc19783a308f2236425586670ffe1d8c3fe87a5127a065c00580010012015422985f50a2e06141f184df1b5a0c8c192881326ee08c471386d8801712ac32f83a31166002446c800b127a065c8b58f6f001a45b40089169007e0cbc62285f48023) (ReplayFast.packedGroup 6 0x1b5c155833110ae00dc68c4857916a0cc45c386610fe61d1c42b485d8a5e207c222862090af283c61f8cd915ae2f9236bc2ab0716197c36b80290b160aec0e98857006e357236bc8b50cae1b5c65a84dd10ca11dc42e486589321124504881f13fd1b5e36b871890c7012c118486180521c6638c84df180a2d246568a630dea2eca42eccef183a2d8c5e286f514f9215e24a84a113b5215642a8c5d08fe31421c5c29907150db6338932308720db242ac489092a3232079c0f30641214667f8ca687170ac42c5865f03a60e2c155875710a200dc5bd4851806e11d632586610ffe1d8c23a8a9287171d5c15586f910a22d345c1899b06920e2a428c64b0cc21fd43ff88510ec62a644238c3c90a31d343dd9373107d1d5e24a875688eb0bbc6538c3509ba090423a8ce88417383c33087ff0ec61ff437787fb0d621fd439382411d22494c63183db0bae266c58c88b116f62d6c1058efb02ce0c8494181c30376113c1a381791e3a044c09c4847848226b41904843948628d452b8ad712d920865d484db17550fa61f48820894709045434421822a37fc947418f822a063a1c5d3710f0e1fec5a684990ccd079634984a3071614a427a842103ca134a420cb47154228847458b0c8e932da426f8b4282ff192c26e84df15ee24c449a8cf90e92157c3328047088e03c43fa88170e9a14e429b86a30d2e1bdc38381cb040200a45e48f291d1635cc0bf814a84631d1c08a928f0522069411881d70e261a6c29b84330c411dee251877a907f32c45db8c090d66299a23ac475064120ee5b784df169111de27784769073254c72089428ef710e4277877a902b1a4c1fa43318662322424c89e8893f2054248849f131920a641c8829168120e62488485167920de5538491154120d6248847f15d120ce0aa803490574d343b48b14905311fc5a8414d81ba0532413c15b104e135c31e89ea904f056c26c4823960a2afc5598a170d662a8a3acc823175909ee3ac827a90472d0c6508a5d0d662ffa3b5c6470ed520564c984991681204e6538499140520366558499140d1f1e65584911a011ef65b5849116891eae3598bd28df31be45bd46eb8b8a190c37547a992de292a3d2cb6d09be2d1a2b4c08b0ad111de21c84768f272dcc2488b4c8edf197c2e38b390b22003a3b5c6490c962d523afcb4509be2daa39ac0b306351c660148d03184e2dbc54486f5179d1c561e1802f0dc11c46244849519051be661a8d1515262f6437ac1dd0e711bc63258253269d05be3d3816f0da91bb665184df19f5046e93d811a8dc7371453b46e18d26498a36bc9f51932127c4ed46cf8b9a087a33ac2ef1d0d10763248c8c833f067c605847f17f9104620e84110171195664184dd1971147628e89e5190517de68084df195517d657c84df15b90c3e61184df180109ee13d8c94861b0c3418780b88a0b14140c584d88be30f2476383cc8bdf315c23f8c488bd3137426f8bc28bc7126424a89808bc3302426f8c2a8b5b16b44c1848d15a916b623f84991309146e28d8af68b2f2b8426f8afc8acf301426f8c268aab0d441e4451d891a11fc4ea451b89be2b6a073c0e710c1145e21d836c89d30adc25d447585e63cf20e9c47118d62cec32581d315a6094c7448a552546086c63b881f089e31420e9c4710c8a31ac0e98c5109be319434981de83a72cec2388c6b09d21fd439e8c5103a62b4c744929109ba2954076847518c1074e628802305ca098426e8c6102b23cf407d86d51982074c0c68361006d03ee0ac82e504c23cf407d818d198111c60078c7c855b13bc238400f9676003c5d28c6b18a20ab4371450b85e2377a156c68f0a162b4c3258055139e137463082ad144a3172156c47f197e1f1c156405589320152285c68f09ba31843388f5889a71a4c593400f98fa003c5d28c6b16762b4c325825925463a24156c0ed1d8a2952007c00f18f9074e17784d30ca5003e46481d3001e142c156849a801f074c5d2800f1191134e083816a801f2cec6288bf9107211fc2748c5d0fea29ec3a6800e83a72e9446484d318d60bbc32286711676314432586610fea137c632869318de074c63b44d3974a134c63d8b3b17f2096492b87f50ffe1d343b182c50642076c12086c714a9142e23c838b055a13bc32944ff8772148a274c6630c962cea273c5ed0bde02e2269c4d309ce2c6a243c03d090d139e2698eb11715134e5d282f5167507f698681fc89932b5c9288a4f03ba3162255c1970e311276942839e88d7077471b445d84aa3502216c1dd0ba6316c3768c628817378c8be4409831205aa000c0011e5901de0008076877f000436743bb80023c621d1c0010939025e0008096873b000448a40e78002039a1b6c001077d04c6000813086d700042f443678002399218fc0011e190c4600086d685ff000449c42e780022a6a149c00113c1079600081e484c700041314269800209a20b7c00102dd0a26000894c84eb000453f427180023c02135c0011b3102e600080b8806b000401a421987560ca20efc45d059606da0ecc1db0d8d074e2978efb039b111415041998a8615ea074c0e902d5020e04183cc828b181c9404137826e0b54741413d87e6165a09bc5c1075a1f5c2dc85431b3904b63f08c628223000479284d30069043600086e081f7374c07d410b8e6a318a07dc00106be)))) (q (q (ReplayFast.packedGroup 6 0x3a2450e41c98cce1fd43e68799011a137c0e38aa916d203dc7998f20838f14bc43c8efa827719240088aa1027616545a1413b8cce1fd43e6852f1df63a241a085a71441004600889ed01ea495c3fd86b1002204ec198859b004a165492b87fb0d62071c6668cc9110e22520e3d2570ff61ac43fa87cd0e9a1fcc325852f1df60d042d380371132217412c8bbb001a28da0d9c1c70e1e1dd2012cc89190a0034271802514ad051e12c885c8277004492b87f50e7a192c09d8df5028e165457541478f9a1d342978efb0682169c01b88228277004492b87f50f9a2b5409d8595190504ee325852f1df63a241a085a714ad004607a92570ff61ac418783310022166c07f84290b2a495c3fa87cd0c9604ec4fd852f1df60a841a089a70b4e06da09dc2ef24ae1fec35887f50c9614d400b82a104a204ec4ff89a5001a138c4b981db042a337416e413b8a6a495c3fd86b10fea1f343258efb0682169c01b89ab001a25a207fc9d713b60034271896d004b076c36640118b3603fc18783750b2a03d492b87f30f4204540d584290e8e2b5c19887f50c9600944a8813b028e220c008825d04b606cc076842e836710a408a92570ffa1bbc3fa87990c96114409c803f11490046325811524ae1fcc3d0846507c61d1c3fd86b10fea4a3c3f6829100220bec29b85390fd61f6c1228602828f10a492b87f50c9614bc77d834b0fda113c12e825b114904ee3e68bdd1a2214bc77d8879006d009632580f524ae1fec3c587f50f9a22a401288391a32192c08a92570fe61e84214846503560f8c3fe86ef1df60d2c22785dc81ff03d4187833106ea166c2ca92570ff61ac43f9874715ae051c07f813a828f0bb41708a35176600345d7413ba4ae1fcc3a38ad70fea192c09d8951175e327c1308df70a5e3bec3f6804b0506097412d80ed114904ee325811524ae1fcc3d0846508ce0f8c3fe86ef0ff61e2c4548025002e241465182511bee3bec025828301da177207fc27324ae1fcc3a3864b0c3e10d469280ff12a2327c6fb88631df503fe0128ca30c96045492b87f30e8e187c14881d10ff61e2c1b4928f05f6349421984350ffa1bbc3fa87cd1bee3bec720804b0bba1a8c0a380fe804b045492b87f30e8e2b5c3fe86ef0ff61ac43c5864b0a6a22a41b4800d09c6174c48389d30ae6091402d81d10dfa4d9c0c88721004a04ec68e803b1bb103d64a486610fea1eec0d980f5163a2c6c9b98b230afe2c6c58f89490cc21fec3c58b25015a164459440f58cbe03d419882be81eb197c4a486610fea06cc25b87fb0d621e2c3dd80f517d62fec60793730a6a30342b382730b22304c4e985d3039215c41bf8f9281eb252433081b30fe61e843fd878b01ea26c44dd89af046310a40fec535002e0d942ba8287035503d64a486610fe61fd40d9830f0c8a197c25b87fd0dde1e843a387fb0f161e6408a875306be167c2a784bf085206ac02e85a912a22fc41778f4d0d3203b407780f5085e0a0c5c98a490c7a09443188971046207f4883469991c611422d4c273129219843fd86b10f160d945fa81c9222112fe6008c05015a2fa21afc591022a19843f987a10fea1eec60481ab06be2fc49b98c2c86bf0d945fc430f8cbe0afa0d9c58b061e2c7c58e842906ea252433087fb0d621e2c592853506d2005c2cd8b2909c6174c48389d3044606cc2b980cf03aa1c6c3b884df08050c3e2c58375129219843fd86b10f161fd43e6859b061e14241af8c0f182614d42e99365120e274c2b883d519e2033c936435f861e166c4a485950cc21fd41af8c01185a10a42978efb05420d045c9841327de06da1afc6610fe61e843fa87cd0a6a22cc08a85a909c64d940ed869917fe10a423282a109c22e441af84bf18311a6633087fb0f1614d42e9857300b61ac44e98907019e138c1b487f30e8e37dc34c87e5060225c22d4c6610fea301461884291df60a841a08b9708264fbc01b456793661bc455f41c98a6a22a427185d3120e274c0d385a9019e091c39881c8861f166c18785950cbe12d44a486610ff61ac43fa87bb0ace274c1fb88b7072d22ce29a89b1137e26e421488b28ceb191433a48b786824dc4682487b90f6198245aca6d0d662ee243fc87f151d22ce15086988bbb045401281390322065467943698a6a17741b48570915314d42ef8c9c914b19843fe86ef0fe61e8408a802508ce04e40ca832f0341227e5a98e89144513263f987470fea1d3437a84c912d52276519800d1745226653886b3177d2256536800d19992236217864c910f0764271488393f6332456b8bd48c9b33445028ad717b512ce5bc8b7516ee02b45a941d38cbe074a007c65f001d044e0678f0a80b3016408940e181c2347a188c673062108b602d822c8343015c61d4039807212ca062c0c50341100601e8dee86c7032c78d41fb82f607ea119c23306c50e76200839c85ff291c17f40ad8c9a02b243fca5917ad21ee3fa87cd0f7614bc9b888798682169e36385a717d921d64bb8037145a29bc56b8a3c868b0d14298855090df21bc24c8495135d21be4d884a117d121b661284df1805219e433847f09322682433c99f091a2e9a432c5cf010e087a198cf4d0661215e91d92090bfe48fa198c57f0b0a0cc238cc35700a7022c02946d78c8a3684141433185620cc21c5c029198a1c62198c2990716) (ReplayFast.packedGroup 6 0xaec16740898c9619843fa87cd0cbe064460482650b9a0bbc3678ef30112076c1ce83bd09ba379c60e8c5b183506462ca869509760bbc3a9869080ab06ac02c8011032215fc32586610fea1f3439e8c0903760aec6f3839900aa4d9461c4055937e2b2402a8b968323192c33087f50e7a064460441bb89ba2b046fa89b48323137c0c88ac2836715fc60041ab8b2201620c8cdf5136d04e65c681dd148501667a681ab00b2192c09c86610fea1d3461a819115263464359847517b1064632586610fea1cf40c841399e9a06ac02c864b0022114c29780370366495c0878df71df61fd43fd878b0d6206ec1988445054204e45f2800d17bd04e651d8139147d06ee92b87f50c963bec08780370a5e11141508ab883673d3401b852f00b2192c3308efb0fea11141508b98835f096455741ab9e9a06bc0d581b3125e1be20d9c0290df106ae02c8f4d035506be7a680590c9619843fa873d032206ae32586610fea1eec9b980370b36003a0d0c65f0b3d06465808df5140504e602585d309c6274c2b881a7036637ea087d2570fe6192c129885c80b3329c08792570fea1d3402c411594be1acc5d7410f80be329a030c77300c103fe5ff8a430ee62af2077c9730d662692030c04b1c8214bc3258253252206f440b8d250666036c35386a30e4a10dc26184c5079638dc66f822f26cd017e325887a8023017c0088b8280bf004466b8061061e017c198876b002219843f987a1196203bc50584290ed619843fe86ef0fe61e843a387f50f32197c08a81ab0b2a12dc2c880ff06ca1a64076888c81ff29446398241225503be1988917186e06ac1b2859517e501860088cd700220c3c198876b00be32c432f8595096e282c21482010cc21fcc3d08273022a06ac7ad911122564474063803d044a0cdc06187070d564b8435d81d706ca019a02fc30f06621dac00886610ffe1d8c3f987470fea3d34087813900c2017c07f865f0ed619843fa87ff0ec601843f987a10e8e04540d580ef006e343c1b28c6681df11c41b2864c80c31d346688a6f199614b40308a59006e2ef202fc011061e0cc43b58f4d0cc21fd43f98747021e10a402f8a0513fa14b415080371351017e008830f06621dac33087f30e8e3d340878375027209cc2cd8d150ed619843f987a1022a06ac214846507c601743fa874715ae1ffc3b187fd0dde1fec35887bb10ea00dc3268be111864f643448d6d02ce09049298c6325060d2c0dd85dd03220c8479580ef00bd04e633087f5186e3044617852d08520a8401b8b94821f32844ec8c03190e2b5c01b8bb081ff272c50289fd0692010207ac4130a4500666508df513f9004607a801100320c3c198876b0cc21fec358810f1e9a164407f81390ed619843fd86b103422e0421486610fe61e843fd878b0a6a0da44ee8365002e4a6c2ef8575035606bc0c281d509be1c5c26e824e8387076c779410f861e0cc43b586610fe61e843fd878b0fea1eec00c865f002212dc0e48f4d01e6043c9b98b5316ea10a494d84e110161d22087c76b0cc21fcc3d087fb0f161fd43dd898d112e226c59e8b43168a28846fb852f068a27741b281c30376177c2ba81d50e261a6c21a810f08cd07263b581d30966387407f41399666287c0068b3681ff2cb459e8b4504962d22079c00f006e2cc2012caa116863a245104019802203d492b87fb004a03cc187833101fe3d3409c801919b2334c358800d14e9006692b87f30f421fec3c587f50f3206a40e4801917bd072692b87f30e8e1bd456b8974803310a40a78dd3085e03b4081845106ce00620d4c4290c9607f209cc64524ae1fec358865f099204e4339814f04c2374c21780ed02060d9c2e585610cba0d0431f84270a1904e644e8ba081ff0c3c19880f30cbe00442cf40f38b223d3418783310c8a009407a92570fe61e843a387fb0f161fd43a6864b0022171c3b78b391c3a220c11888b4804b03d492b87ff0ec61fec358864b0cbe004425b830f066203cc01280ff022a167c09c813b19523cfc52f413b80fa32d209cc2730402173477981db222244ac88e8f5b034a089406180c70e0e1c2c970873303ae138c12440f3861e3d34198864501ea495c3f987a10e8e1fd43a6864b0022171c3b78b3910861acc5d78ba7133e0d94784842080fb14d400685d3149a1fa452b4059806e20fa008c59b027603d40798331002204e42ca876b0cc21fec35881a100b201f20d0cb5716aa0034511407d96f228a40068b7480b31dac33084dd0ff61ac43c587f50f9a1fcc1ba8df70a5e3bec7208347069600dc42e81a9089e016403e820b16fd01f61b4800d11562c5c0ee825f093a16aa02cc6610ffe1d8c3fd878b12ce28bc5158a1d25060da403e825f0342016209cc0f30b360cc43b586610fea1f3400885950d8e071c0ed8b7918b62dd202cc7ff0ec61ff4377928300b204e209dc0f501e60cc40088b450ed619843fd86b10b362d240068887144103ce00880f50cce1fd43cc87cd0b3603cc4c78aa3167a2d5c07b84dd1cd64a949538b4f0c3a187c1288b0f08a2326c1a082f30b4e249440040f38c920044079897f027616544ca413b8cce1fd43e681c71d12259a079c595027610a4324859b01ea199c3ff8763002207240e88b79114e228c5148aa902ce090402a80f283a30dd40db81d11426082c55541d180aa)) (q (ReplayFast.packedGroup 6 0x1fcc3a382531a4a1ffc3b187fb0d621fd43938e9102ce318c1209253019a175c2ea81cd1001018606e805f01de018408a8029028d04562cb88870afe17d2030c05f01ba153c32580ef0cc61fd43a6873d002204847a98029071601842bf811509be2a1437a8bca80c3192c33187f50e7a4a443fd86b10fe614d40068611088e01820a3c10f0dea285426f8a1881bb164402f4061946a3a7432586630fea1cf4948804704a61fcc3a3874d0dea0bd466f8739051e03740d381cb0e1a03f202fc01100be01844cc4117906a2b542428ad880c3192c33187f50e7a0484118929104f603b40cf87110bdd017e0308b0100c2192c33187f50e9a1fcc02f8037107e03fe0a38ab880c300440bf864b01de198c3fa873d252203b40cf812100c2094c28487fb0d621c9c0d481d31ea603fc26e8447102e1be417293af02e2339408b8a7881ff192c33187f30e8e34943ff87630ff61ac447c8c8314ba328c07f816718c6494c53580cd0bae35520d4c0110c9603bc33187f50e7a4a44076812100c2094c7a98ca709ba111c00b86f9275e1614670417f8352146c0d4864b0cc61fd43a6873d1ea600a40bf8758835303bc00881210273018432586630fea1f343f981c7036e043c12c86f510ba2852087cab109be2ada030c64b1bee3bec02586630fea1f34720852f0fe61d1c3a6873d04a64a440de8817021e34940308433086a352208bc07b18c609042d1820c81ff0bf408b828e81eb1f342d340ef80220ac400880ef01fe03d43258595086219843fa873d027206a40d7824b002e15fc61c424b888e10a49488abe83534ebc16741398c9619843f987a10ff61e2c3fa873d01da4a4455f8abb035215fc56340f585622fec32580f50b2210c433087fb0f1615fc25f40f58c96067c07a8abc81ff004407780ff0272192c0cf84310cc21fd43dd81d326e630d209cc0ed020e192c33187f50e7a04e4948824f158a11fc214852f006e06bc3f641398c961cf43e69291158a2afc23f81c681ff0044158801101de04e40cf84310c9604e476286610fea1cf407f419f895a050209cc64b01da041c83c8abc81df067c125825d01de2ff4605864b0cc22fbc3f987a10ff61e2c0d4857f184503be00884df033e192c33087f501de1d3439e812102720ac455e41398ed24a440238ec5005204e45c68d731c8a0c0406c80fd09b6097e6c086da84bb1654125425b85620042125c24b0c96067c33087f50f9a1eec5fe8c0b184210a4297937105420d045c785a7006d092e0cf801105623414117c64b0cc21fd43e6873d038e137c07f40ef81da041c2af84df157900460778a0b002212640778cb083fb2c1407ac0ed20f103be00880ef03fa263424a898b093e197c240847909ba264427780f483fb004424c80ef169904ae2b28aac81df04ac117864b002207f433187f50e9a092c12d80ef13be12544be86b309ba16544ce82bb138d03be008822f025607f412d824b0c96198c3fa874d0f76097422484dd26e227bc15d80ee84bb08bc09581fd0c96198c3fa874d12da275435981b7133d096e32586630fea1d3432f849300521acc4e1424b8022096c125851c84b700440fe864b0cc61fd43a6822f0cbe2554359825a83fb2704095c011093212846288595002208bc24c81fd02562edc0db8ca684b706dc433424f957e29146ac8c0c8497197c2ca86528463192c33187f50e7a4a4474e87f30e8e094c69280da845f0044118822f13be165424a89ce845f08c41178a0284630044250849904621654628423180221264653822f8c96085206dc0470cc61fd43e6852f1c82207c0de87ed01b60ccc6a2844c842b198c3fa87cd042904ae32586630fe61d1c12c82f5051e04ac57842158a5e21e440f420b8c963d5a0d7c253035d07f600884991811074651e884717c1073617e8d54839323ac6dc8e028323055420483ba80334fbc149871c802300645c1801900220c3c19881cd03a23d3435487f50ff61f343588b4d03222e1c58c8a310de62e020c8c2bb03221e2426e8b630392318a0c8c1911639074600c830f039a2d3426e82ef0c8a4e0c70441cd80323d340148055039a137c5b941cd931a2d0478484a883932d8c2e98b5e8377199c3fa87bb0e920094994805989be3c3a02acb2109be2c7200cc05900aa006432586610ffe1d8c0088f4d037632c469381c9108e2a620e4c2bb115906ee32586610ffe1d8c01481c9037628245f084ab1a0507264ec8a61195a27dc64b41bb83760bd426f84a3064106ee51e89a913ee2f32044c0291762137c5e6405980aa30f200cc5910022015432586610fea1d347a6801900b223540448ca1125e2f5c66f814314f6206a044c2ef0c8a00dc704831324de0c0a02cc0190662015461b8f4d1806164432586610fea1eec61780370a5a4f640e68b9480333d3432580550cc21ffc3b187f50e9a1cf4582825304ee0164044877314b2006432185c5167226a46fa8bb0811325dc6fa8a6080b32c144de8df51805015632580110cc21fd43fd874d0f9a1ac402a830f06623d34044805909be13740d581bb0576379c53d839902864d9466f8bde83772a040068cec835700a43d58a8c811300440d580551e9a32d4430808917ca1bd454e40898576133202cca67001a32aa02ac1ab00b2004402a8331011217846048191187e30e43d48aec8323) (q (ReplayFast.packedGroup 6 0x3c2478a83491e2e27243cd8f1527b214fc250887283fb0ab414881fc855b48747e3838124410aa626781b88527194c1064291870e0de47e4428786923c2213dc3510b820eac480427780222592132c159087e0ec426c42638d2a279a12fc24f09be1f4c46a425d9e12137c12d41d18a92170c0e8425b97a630ac17a8b72849f32d42f98cb0849727ac29142319392125478441398b82373c09c85b4845f104c2e083d0844748a48fb85a5245d08563378c6e841b48ac7e7837f244906a60d48fce83ef098413185c303ed07f67e7837b244907de31d826303a30eac6e741cd893227e20e3cce709ba32920ddcd211d8634620d9c8e914c506be29f8662835719bc33984d3020e15aa0d4d22b070a48820bfc1a902fe0dec1c292228353487c7e3837f2439069e1c2837f2409067e42d815f94ca125c4bd4031867e0cf401880330c8a02540af84eb04c2170a0c8cb4b09be2dc20bfcfc906ee3f3206dc92901b61f547aa416f83a627320afc2931b9d030e28880c2827308e40fb40fd895e3354657847d18e902be05780fc82573e347c883771f1503f607e8fa4820f08ec39a40fd9f3e0ddc7d040af815e0e141bf91d4815f02bc8f040f39f720ddc7dd40e182be31ea06dc38506f644fa06cc1a51c263aaa052cd0309be32b202fc65b094e0ab202cca3909ba28d2012cce909ba329a008c01100be2e0a008c0250afe3d3402c801100be029428481210a7e198c3fa87fb0ffe1c9c358876316562e1c5188e910482318c92981670642175c2ea80cd02f222c46aa40a58b22009612d802500be2dea012c01100be016405280d9004a13745b381b7094e13bc292817f0a4605c420980ed001e0d2409540d98b9e023476280ed169a04ac1a4834116fa2cea052c05900be004405280db0fea1eec9b88341004a11241a480f3095a0aa2052ce0f0429016600882b100b2017c32f80d9014a03842be858f0f7a20ec44389070482288426f8a2681b3017c33387f50e7a3d3401480d901fa137c08340fd95424d3458640d980be01640088f4d00520fa425e86670fea1d3439e812101b2137c5538b13055e261c223857f002e2daa06cca21163a2a845868841037e09544c381dd058a036407e411582f23552083caa7269a2c4a02cc0110562017c7a681070e9220dc01280590a89041e7a6805f037503f607e82f904bd038659084911639036e3318649113e2cfa02fc0110562038406d805f160a04542a7810704a6192c95180ed0cc61ffc3b1859103a24ebc39641078c96198c3fa873d0ed21ffc3b1874d14b2041a070c25b022a036c02f8011160a048407082530c964a8c07693af036e338a070ce9d0c96198c3ff87630fea1d3443f864b0cc61fd43a687f30e8e094c9518e9d008e349474481bd10d228f417a8cdf24a20a34400828f16ca088c0f187b70e4214b40708c4a822b017c61e41078c96198c3ff87630fea1d3474e82532546011c17a92511c5e0c8206dc05f0c96004415881fd1d89017e00882b100be04e400884a71e9a041c32580db0cc61fd43a6873d02420454292817f02de29ec0b8814301da337c9488ab8822b14240c884cd09ba2a0408a8af48323142465a8ae5022a299a09ccf4d01b6192c33187f50e9a04e426f81aa827300a40d441078b2204e41778011020e017c0c880db033e069c32586630fea1d340d781c709be06ca0e3c64b0cc61fcc141825110b904e6008805f01b6067c0d381910c96198c3fa874d024206bc26f813903672f243598a828273192c47a8138835f004402f819f034e06a632586630fea1d3441f41a7832200a20cfc05f0022192c33187f50e7a06447a982150562146a06dc0110562036c32586630fea302439e8acb2522112c22388170afe2b7a06dc0db1596292c7448c3481b7017c06d808d05e205c4076864b18120b3c15d81af25462b2a06dc65f033e036c0d3855d05e219c434a8690834f301444381b281b7036c046864b181230d470e881f03a60d0479040db8022192c09086630fea1f3406d87b311ea071a06dcabd04a6192c33187f30e8e34943fa873d157a2ffc5fe92a30ed2036c117416f887205ba0cfc591033e017c3258011032200a433181af0fe6341442e8c08833f164402f80110c96064433187f51a0a1f343dd865f038e4dc440488308323129c9bc417f894e379c27784fe828f098436a413b903e0d0433180f50fe903be653847f199d017e12d805e80c30b9c0c8803480bf018402f899881bb037424a848915a90376567847f159901f65cd8489174d017e32580ef0cc61fd439e929101da018402f8011024203747a9813b0a12067c225807c8277197c2ca847a80fb01f408a84f880fb32242448c4c80c30184284805f0c9603bc33187ff0ec61fec3588011024201f42c8859502762c2450d888b111e2b4c0b38c630482494c53585d7064203340e6413b80be01f42c8857f1612221c581407d80c2004402f85090a9e192c07786630fea1cf409082532522037403e80f1088e137440b80170a6e14e42bf864b0cc61fd439e929101da3a7402387f30e8e094c69289510d4e1c3c0e586f5022a33ac9d78bdc80fb037400880610c96198c3fa873d252203b40cf805f0a1215fc32580ef0cc61fd439e8f530ff61ac40088121027601f408a8a5e8277198c3fd86b1027632a208ac64b0cc6) (ReplayFast.packedGroup 6 0x69c079407386b601ca074c1b11515039e25d849b13a1032681d904d1e46411c813858120a502ce0598f04812f00d41d8809681870fcc1e740b38c722bba056ccdf015a4942004c2990011018626f8bc8804b2f3c26f8bb2801300242c882ab018600940048061056602cc4e440c3804a018415583130012171c18186748167004433785bd0ce9018615582b3004a018400889c900120ac40618d0d0166076c2e486de81870aac159806100221e0a059cbe714222e240cb874b24a101861598009056201842cd849a80c300242cd8060815b076c0a180a080c300242c2866f05de0aac01282b308e20c4c00482b10c8a0a4425d8d6504190096159802504360aac008814f0185009600485910012252c15582e10012098401280ad0bd6014c0fa85b1001216f4170814f055610541e4835706a204240304025815a0aac1708261001217ac02985b105660ac432286730b7a3a1c25d8025029e34dc30783c9079a1b5c042865d06d627ac23740ad812a042421740319efa45f48d0916f232a462c22a837b0465001e3359077070a001a012c58500130acc1558025002234ac15582b3004a004405689c9001200c42478be71a52039c5c48d2304b214d42e681c30f2902b600485950166053c155802500220acc018848f1a4631f40568a9f018703ec97a40ad802234a463187e325ea1ec40a380ad19b502ce155802500220acc62040318afe0022012c2b3006234ac01882ab004a0c4c00485950afe1684158853f0cc61fd43ff874d0ec631ec5078be5187e2e1c25082f515e2494412c8321032a4c9c69981291f1100c6155802506260acc01889c9188202cc7a68a9e8167090469e832123963edc8ff876101920dfc358823318c501466a683ad079d00c61558025001215fc15880311e9a14fc33187ff0ec61fec35880510482318c19085d11e12331c20384dd03b60eb45e38e0116cd014633187f30e8e1fd43a68a4112fa28c45338f1315ae096416384a909ba29d40a18a8d14f62a02018c2ab056600242bf853f0cc61fcc3d087f50f3216542df82b10c8a2fe461c89c11656128401880ed05de0a0c604863109ba307c711869508ee30541b2818e80630aac09a83411812137c26e84511856307c2148e97182900960048135085e14f4130831700a23bdc08183530069002615582b3004a004469582ab05660094008800913920c4c098848f00d200c41ba827301ce08048da8c412406474c7e98245007a030c033400985560acc018802501661b340f4842f029e004407d800901d2203a059c1b7016500967a682b302be00c41558025139225945f38a9f1a5631045c48d3d04820fdc97a8e0103b64a0405087d706ae055c086402582be04c401882ab0a7e198c3fa87f30ffe1eec3a68763004a05bc0c4817f1e2a3c2402084df0b820eb41a0890104b506260dd8a9d17ca30fc52c8b8682ff1d340bf86890a5a01040c484450c42071c190824114620a8452041c7973209645954189976e299c5a68a59181105fe61a8921152505be61c8a951a423c5c49040258556057c098853f0062198c3fa874d05de1fe40129349082609ec2e092f90a5a01041a0822f0792022c0fb82830206002408682a91dfe076c18584dd088a2f1c1508b66821309840a7810902060024086831682bf10bc130814f00620aac15986450212040c0868317001209ec34a82ca8263162c01840e9811a0d4479040e780222a7c5f38d2b18822e2436f8e928167004468d405385ae0c6416b818924f900c6159859f1e9a014c13182ef05620acc1558031085e0a0c238831305de039c00889c91d9618ec318863d05de15ec0598131096e11dc074413188e60a4a073c2ef267a0ab2018c64504fe04240818329005a0cf419d85af0a2e00c427584b70ca6004407383130b8627241118937152d039e00881b7038e2802029cf4d05de098c07382ab00a600441598645085e0a0c1898471139218dc09881fd0ab60b0a098c42f002205fa073c103021209fc155805300220acc13182ef0a120ac4322816f07ee31f450880e7062609dc4e483030262057c11884b70586195c1b683c5263215ec05992ae846346cc7e7912f090e460a073c0e7002228440e38497196d071e01b840b1a2e30cc1208a9082df040c084827f002219140b7817f862611c44e4817e82df00440738383036e31a2073c01108f212dc01b836d038d014e07382ef05064cf402981f681cf05bc081810904fe03b415582b305ba0bbc13182b10c8a039c18982af096e07f44e48bc11e1210a411842af862603b42a1866f0cae0db431f84270e3e174415d89c9055e07f215dc3f70eae0b3a073c10905ba150c3378645029e0c5c00480e7096e194c1768a11153e34ac15d8c4085db0fdc33782ed09d60252176c26501da150c213862f0af61744167c6670ff61ac43008cb5059e357216ec1d318f905be13f80ed05560acc158864502de11c416e84b707050b7618985430cde195c31f842702fe2724118cf151e1208c4167c3490a1905be08485430cde19140a7831701ce12dc329838302de074c63c8bf714a60aee120840a82bf057c24b8cb31a7a301a157c51f04290ab61778ea303ed098e15982ab05621914131849b09761d4c34a8645062611c41779313042a00444e491d1240246cc7e7803920a60f141e381a88523))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4488400f81c608c403e80190a9e003c0038231002217042a781cd01ba0d6c01681d1012a0eac21d860b079a2e7c0f580850c5211b4080c9eb06d5038e118807d0032153c071800f85ca0c4c007825d0419038e0038231002201f400c81210a9e073406e835b012a00c430584fd173e3c0c72b8efd1c5a143c6b140dd8012037200cc07d0462004400485c10a9e038c17281d101ba0d6c045801881c74b040e680070462004432f84b1001217042a780dd06b6074404a83ab0876182c1e681eb03be0214314836b13d6160a06ec23100224a04119407d8b36001a00cc3cd075a08ca003c103011a08040048007020a142411880110b42153c00c807d0826074c4378195092a12844c681ed0196267a03ec00927de02341788ec501c605b200cc105046200449a48103011a0bc4004800708f2153c0e68ec502da03b4080810d0032104c0e98495091207b403e8e972702062c237407d81ba2cf4724807c8207040c00481050a9e001c0c7823100223a5c457811e817f02fc6d44103820a001c2a781030826074c24a8009023d040e00380090a9e04dc082800708f214a433f81cd0462004413d92c10a46055c091810d0b82162c06183a703e20e5c1de80f395a205b2003cf4d000d006617885c127de040c00c40078462197c0048007057d036e2e083cd07a208640b840c98b820f342da8dcf010a01da05ac44f023d001e08282310022153c08b8007075a4d2401880af081e106c05a85431e5e070c27984e6816b153c0d040af875a17040a2403184ca0742003c0af04620044004854f022e074c0d9814f0cce1fec35883f70c02174479783b9076a0a0400381bb016a0b9418981fd00620324784802b0a0102d633387f50f7605c4076811f0692143430d8550815f001c004854f022e074c1188011020a06cc0a785430b8236c429485230cfe397c0e680af09ee02d404a8eff06b64aac05c827110ae07cc14381a8816b17046d884e7010a034a057c105000e14a433f81cd036608c400885c10a46397c08b80090376141c0c5816b01da02bc125825104c102be11880110a9e07441ad821c800f08c400881050366153c08b81d30012053c33387fb0d62150c00383f70a3e18042e88f2f1dfe0ee405782e503b600240a782810cce1fd43dd83450ff61df43a681bb024204fc40181690286047c26e8501069215441c8861b0c3a14cc01e8e7b0a1a0b2435c88bd156a03c434b40af8b8207ac0cc4007820a129c2a7811703a608c400881b30ac61704057867f05ca149c0e88e5f0a0e062c00380b506b5001e0038104815f158c05781cd0462153c00885c11b620d6c0e8809507560f3404284e702a23932057c1050a9e074c003c509024203cc0038e2701b602bc78f82250dfe1c046bb8b5d03ae069409541b38a9e197c2cf8117820a08c4008841307ea37c433f9349039a045c0abc5c1075a13c427983cd010a02e470b8639021a055c74141178b16045a0a7c1b31d12053a08bc10507ea199c3fa87bb0cfe073411880112692104c6f884ad04f6045c27b84f5024607c495781b902d907c608681e51aa203ea0dcc231002204142098df107ea19fc0e69349001212b413d86670fea1eec08b8123021a00d427a84f70376021405c81f10372050412880ed04c34a8c3f8811e824704040a041178b820e5c1a085510a56030c1d383bd0612141a061c0c30b69041600482310cbe0afc7a681231222162c118823303ee1fd439e811700220eb498f81572672244402881050219045e08b88290ee6296a091c12104620044337865f0d2a048c100808d15e63d246c8809f1ac504f61728e850c7204f2082c1050e31096e0e6822f03c908ce3718e89112508c600480fe822301fc08841318262246a117c155020205aa115c5c1074e0fb41e4422387821c52028c5c100a1038e0718aa4843b162c1c181d283ef199c331864b0f2503fe0cb80ff0247048c26f811e83d718ac35041e5812a3bfc0fa8034839b041415a41c78b82140c9778ee8827b19bc1d68e2b06c20564413813c838717041d68e2b02a6139c1e74153875a054c26b40ff81fe065e04685cf05d103fe2a780ff08f20264209813783a6125408fcae51d12299a07fc11f01fe199c3fa87f301d628c432582530386217453340ff823e00dc2658b0515ca19843f980ff1559047e03a86930b82499408f86670fea03ac0cb84d3026e110a0cbc6670fea03ac3a6873d0d2617049438197038e134a0cbc6930b8249941758e7700b2065c17984d2823f1a4c2e09265250e01d426586610ff61ac408f84d3038e04dc40e41c7831a0c6c11b823b1dfd047e34985c124ca4a1c03a82eb17c636dc73b83f7081e053c30085d109a63bfc2da83a31c6501d635784190b8e4cec08f84d304d6021403a4197930e1d54640400182b239cc6e080008247065c57f40fb838e0b9a065c64b0cc61fcc3a387f50e9a423c17a828d24a203ec578880116b2048c06587230e023c7a0e3c1f505fd06ee32581bb0995070e7448a9883773a2451841a795963a2452541979d122a320cac5e311f9063e328851d1d1216b20c4c66f08c505fe06683d882df4cec0f24111a6ba044209bc13706c1057e3258b4c80fb01f423f87ee829f237457041478456201a098c491039904263498e22820707ac10e40fb8c96096435a40f3938a) (ReplayFast.packedGroup 6 0x190c0598c5d0cb6090c18b813506b20c42059c29f0b22086c63d850908a6192433187fb0ffe1ac43b188ef17f229540b492530482059c631833907b608d405840ad8b26002c63e85090b223d34056857f0b2231ec0d987f50ff61ffc3a686b10ec62e941ae8bf914aa31c4120925318c6059c2ed85d9064202c606681c8815b3d3409b8c7b174a295463b857f03ba02862718c70812f14f40614095853e08c2041c095015a02c42e383ad0166028417185b9012e056c2f5836b0822020a058c0b10b8e02b433880ff0a8e134469b86830c5249f2056c0b10b0a0e941d685c706de02b207fc645274d02c62e384b90c4e1e9a056c615014b106400540958d1e002a044c5c50c863812042c009131101ce2e586710c863d340fe86e10022099c030c8d30161015620d92aa80a30fcc2fd403188c20d8c39740258a0a13f200dc413001700c402a801b050a002c0288011004a02140524025811201840128055012a014400d828500160044359874f0e7e1dcc03986ec8113018400d802504b2002c0288095031e350468240858b32040a039c59919f901862c8805500360a1400580510022164c684402580aa025410080510052006c142800b002200945da80730b1a0182039c01b012a0804028802903ee015401285c7050a002c0088bb50d6e0bbc08782531a82022202ac09504020144014805504320254005820100a200a402a801b050a00445da85930036094c04a820100a200a402a80891a82018202ac09500a2006c02a82411c02077446a405580161782028c095040201440fe87f880a3006c005809500a21fe402a85e110a202b408b87510ba21ac463185911a1501563fc8051001601842c8857f024501463fc801b001602545e885e1015a1d3c39f877300630024039401f84820bd43ad80ac8037006c0d4809500a2006c00f883b04820fa400580550322004400383ad0e92101c2bf85d11c7a00c202ac0550b1200c202ac01b07d2025410081fd043a095475e85930e91014600d800b00a900c600d875e803f006c2c88749000e16640c8401b8282342c3fc9339012a08040fe80ff0b8200c41d680510a8615fc3eb8139003e06d40b18085079a006c5ce41639de217b42a186590b8207940e1818d052d01463fc805101fd030e1d685c11c56032c06183cf0c4e135c1f68c530429048e1d685c10c8614f42c980c3079e1a5426b81f502ca0852028c095040207f4004800b0bc22f4403985f70482095475e88510a7a048c2c980511142058c46640ff812a08043fc81fd0016178446a8bd101fe10b42fb40ff8b1200242bf80fe831f002c43641418b32164400480ff812a22844288e8900e5002e14f822b0462002c2bf885080171fe40a0867100161bac14f80fe8283050414f8232828308ac0dc864b0ff2048c04a800900e605043318e9d0ff61ac42ca818f0406180c685418f8c96198c3fd86b11a16235427186011a020ff4638414183721fe4004807304a608ac32585cb012a08040fe865f075a14f402887d7031e030c1e78561096211ec0ed84d703ea198c9518341028605843fa87fb02821d343be8e450ade00944ce89a71346154c4d041b983720a7c0d4c009035106e614f87f90246172c04a820103fa08ac10e883b0372092c04a87a503ba138c5c041b9843a0bac04a852b0a7a06e43d2424b875a14fc02887d70186135c41481db02863982119c22b0462214207fc22b01fe2142115c00900e608ac45087f90ce2190c175868d0dcd08ae428822b0ff20bac3388669114108ae04a81c10ff2080415c81fd0b822ed471d8102811302541008088843b2c3426f8b1280c301845d642198012043a106c9870e761a7412a82f10d8e076c16481431bbd02567a6809483fb04f401441f78bd220820fac3a70736101a0f8c6730dca4ac20f4c10d019507660f481f5036d057676280ed130e1cec34e81d91ae5025e0ae8096826f190c09b41ed8ce239ba0f5c6430ac219dc31f41e59b62139a0ebc64715f61dda0ddcb8501fe2de2010c0210375074e0c6827080430d6409a80208377172c1b3893b05cd05163218144837309540dc8755265d06e60ee8a73130d04b6075812c8367198c3238c7083532a9c26f8aa08347017403883dd26350686112884c833308c40084195827a032617286710b820eb47428361104e189c31c92690191063e1aa853d0b1e15f42e583cf0456101a0c5c1c11b9905b63498e6e82d32154573415786ee068a0a7c3ed0bf1051617586e6826f19bc2df86e0825710441e641238ba2097c08bc53d1c5504161a9835904d1040e3e48cae810f021c06940db81b64f62080c08d0e3a148c268816c81b7036c3e040e383a202ba06eca5503822b4a06dc79708a1032e2e08e77075a030a04ac7b5151901f621185c7010a0eda039cde515fd00b613383168037105c1ad400f803600b403940079e9a08c40088007001e10640fb87f50f7601f41d6866f0c1a38ac31c852b0c4a13646b281651cd22e7203ec009000e003c20c823280b317041d5855480330b9412d400f84620024187800f000e08c4008854f00321a3c293841f234617041728a69045e073406d86290c4a079404281008033003c003937908f208c40048011037619843fa841f0a1216842a781d1015e20740758059034e032c518400f8462197c00482bf001e)) (q (ReplayFast.packedGroup 6 0x199c152813083ef002c33381ff041e01c426e8a67054a1f2c2be88131d1207da107c66700be1dec3e541ff8cc6191c333880d1956017c0fdc4dd00e107de0048ae4839f05e41ed80cd060a13b40a7418b8316073a035c6250c863b9a018c06b006107d60358d5483e301ac42441ef80d618220f2c06b06c50786035845a83ab01ac0fd41c980d64b9a0e1c06b1e5505fe035817e837301ac35241b380d633ca0d7c06b27e106a60358576800701ac00141a180d61ab20cfc06b272d06460359306831f01ac351418b80d61a6a0bec06b0d2d05b603586d882d301ac9ba416580d61eb20b1c06b2635053e0359342828301ac353413d80d61a7a099c06b0f89045603587d882030a1400a40e39e9a2952034c069029e0fb41da8e16818707043c040898da6493a038c089018601c463080e30b2a33a2073c2e50e0501c60388089826633da038c07119ea1644073407180e215fc073407199da040433387ff0ec61fec358813d183e01c4090892b011201ac120892d24a6059c6b68339019a0fec08a413d856e01c6035813319ee00244f98af50202324c07b813d183e01c467486f103c216447a686dd0cca4a9467a8a810ff6187430f8257037e09042bf878b0a1a37f419c8ced06860ddc1168574827b002457a89f301ee04cc67b81010cce1fd439e800915ea0a7c9488b668267164c073c0e719d104060738ce91b4e164c67b40e7992601c6004807119ee2bd4071ce89011101c60048af50b3a01c2061c00915e901c6630834900e20704044cf4d150101c63208559178e002c34581de80df19ec341832b1a7101b61378ad280d7039c03587f50cc6191c4a88667121a12542c588ee80d73d34061872700d601bc4a38089128e1c9c038806d00d601bc080800b05a6394400482d11612020c20c859b01c504060a084dd10be1d34038835d032a214a061c74d01ce00240b2806b00da1c9c0378e510b22257a044c85905a60402038c07101ce01b418e801112b239043e787f70cc6199c04c800b121a137424c81e100be212a038c95901ce01c43e787f70cc6199c4a3864712a2039c2be88ef092a2432038c07101122542038c07100de14d42d5406d8316039c46d823100da039c0d780898afe251a036c8db0fea01b404480c3027a00243a6816302661d340be888e8267039c099823082c7020c1c78884827b039c04a891d09ba23e2061c0e7012a250a044c0c30fea1f3404482df0ce6058c4a9816d120a137409e892682c701c403785ab0a6a058a061c0c300121fd43a6835d0b222c22061c591118901b646d818b01ce08c43fa806d128e1f340378c5b02c501b607382310fea01b449f800911fe1374491874d01ce01cc0b4406d80da21ac0614165909e21641ae84dd10a601cc42f40c3818600240c740c381ce08c43fa874d06ba06440b287f50e9a0d7407382310186065445f40c38bfa14f42bf80c282cb247445e82df02c9064626e85c111f2190c370800a831f039c11888850a7a17f42bf887d09ba2204061c00b0d26030a0c5c29f11b505f61ae88ca82d32c141ae88c282cb05b400541638afe25420a0c009109d0406004887c81cf258c00586410d1604046b48af300e201ac03786730ce20c9c0468d7d01ce3632080c68b00e201ac0378101064e4d4c6be8e8d07720fbc29341018282002444781010d1619040b182cd03be251a0b1c1010d160af40b4816302c9040615e82e502020b940b24101911e05a407b8101119505a6035806f105e2094416835d0ea21b441698e51107a1644422416381ee04044298e6f02c50596036806f10b222e430981c10b2623e20b1c06b00de03dc1078101117d050615c896281cf07fc07341019cfe0d7207ec5c7269503be9a093d88133122c04c8cb108f2002c07e809926f2323432486630fea1f3442a8413102a0fd4008867f053604040a0899911ae3a240774099892a11fc62e859501de11e4005847f092a317420980990022335c22584490aca0594245413b856e004207ec13b01fa10ac2ca865508fe323a07ec13b10aa002c23c937909ba03f420e866281fb03f426e800b0fea1f3407781419b0615f41cc8cab049e4d8a07ec4dd0cbe32842ca80fc8277002c32f8199027603f42c3829b160a3a240a084dd14c2173c0468413076e37c20a0ccbb08fe324209dc13b089213740f0881e827714bc0a08c8d0c9204ea0a0c1410012058a0a0c199091a192433187f50f76235c0a08e8902cb0a6c4cc416395aa3a2452b415b81d61d743f0851282834ca400481c11311048e00482be821f094c75e859318d5040e2cc8c7a81ff1f440c54073832a01ca073c67103e10386172822e805b152c01640b382fa36f2058c8ef016102b609080e681430dd40cf4015967631ac00a80ad0b2602cc1ac835304ce16447a68c7b01c23c9c07f85410afe076c0508c7681ff0b944f88833111103867a68267060e326c2a081ef11a10056635859118d62cec05980ff0a76164c63d80e100d2040c00a8f971fbe3eac0d0804b0e261c241a7832f1fd10056063801523ba46a402580670d761c241a7832f23cd00561128091237a00fc00a8cc2812300f404881a0820731ac29d86030fc61fdc0d98c7c81ff3b8c63540158d721aec970870903aa00541a740b38b2602b400580b3189e13740648c5e81673bdc29e82670ce6) (q (ReplayFast.packedGroup 6 0x34fc10186830d02085c321867b0c82358c0d8852901d2001c541402780d6005402980271a86355c2b6801b1abe0f5c1c98d630b1634fc1a0804d019e1a0c340804907320ef41088205043e34b46a3804301421e3c0d884028143069499686ab01422d62024c01b1abe0f5c0268d43044a016c067806b1ab60cd40568049262a028c0b140ad9ac6116469a405380d6355c6a18d3f034a013475580d90e3634b49bb805280d7013400d86430c4619041ba80ad1abe350c0678225016e354c69f859f034a158c75580d90e261c6c6bb92bd1a5a49ac9bb83bd1aae01ac6ad83d7066a068c70383a106e613942d08d671c36353c0f78d34816f006c0568d5f06ee355a056c375009a006c32186411da602b473a859f0ac6394c6f08eb525c21ae475b81291c5102b61bf8e6d009a0dd400d86430c82167c031856306fe3b4c1ba8eb525c21ae475b82130242190c32287051b6a04946ed404d80363aa46a580ad00363aa46a58ed3016e1afc38086bb266e1ae4731867b002a02ec05e80d11c7e00f4060864507263a7c7508045065e35fc0c880d50099034609f8ead1ba2145470c40c18a52002a05ec01b1d52352c76980bd00360054040c67b0102002a05ec0bb1b5602dc35f87010d724b546e88127017a2d8470c40bd9d5a190422984b50a123c7c70c40bb9c3204a46e840b7815a377471f40ad86fe3a82051cd3502ee34ea050cea70395018e7768e5280a70ef46c28d5a8037002c20986430c82005400d859f0ac6014c6b18f631a7e352c1e18d2d047a1b246bb8eb51a85014e32186410036167c2b18015017a028407a401b8c8619042cf801b0146018c2b180531c7e38647598e631ba20f9c75d811480a7015c06380531c1a397471c8dc702f60f9c0f0819f02522c42029c05307ce0f7c7408ef901b20ee46cb4053818e014c7088dc3030a06ba029c0c702f606bc7408dcb0452045200dc0a30036018c05683ed1aa2158c11d86290d06040c09082b706260c64160805305aa05cc26780b70176392c7108e6d1dba0f7c0f840bb818e0f8c05d8dc7035e372a05dc3e308be000c738814d1be502de7508dd11bf2053475240ad854a040a051c01b00c602ec056801b0c86190405180b7047608dc21285190b3e39647578e7d1e0e3a542b180d90af2364c2d283b91de902ee3208285054a12ec28c8eaf1c6239f43df8de8815b190c32080ad1cb23abc718859f0ac639f475a92e10d7239ec0948de8815b19040c6851909d20c62031cd3b00c614646b3817b0c8619042cf85631a7e352c6a180d903e234b41ef83b91ab5018e69d86430c82167c2b18d3f1a9612ec258812108a634d40bb8d43027e3ad4698811b0e2d006e0608063072a34fc6a78d4b0036158c69d81791a8603640f88d2d07a603441dc84251ab614641ef8d6680c703041ca81010182006c2b1810f00c6142428c86830cf60cac3118629052e34e409080e7015a031c73d86b90d7e4b843808eb51cfa384473381871d9d02b674d8e191cc617946e840638c8212ec25880ad08a6039c03192710515018e01e80bb01a2018c35c86bb25aa4b8499b812d1d363a646e8412d9d6a08f46bc410f827e040e32084bb096e1464145402b9d423ae4710802b1b0d04060608e43072a0054725837b1c8e0ed41e18e4f1aea0f746e38e3f044e190c32281830efe101435e8da28183006c2c5801b0ac6005405e80c11ac603d67568ee506f63b441e18d9101b239e2060c0150142352c6a78d57044e01741bc8d53076a0f0c6ad8d2d07ba010c06082090fba05e469d40a1802a1a0c3208681070e0e047648ea10786087c6c38209013e048405040bd9a7e392c1c08e568163031c05e8d7e8037190c320801b0b3d012e0588d53009634fa073c121027e34c46d58da51b5e0ffc6cd40e3844a0c5466140dd82ee06e2058c03f007a391a04cc1d50d71009e6a18d570ada35aa00ac027002a16246384015802a232404c80270ce22cbc005401581ba02640138015174a02c4071401594aa002400a8ad281c729540048ad318ca136c03881fd174a005612a82851d7a005206ecb3b14aa0024569810f004d02c633980e68133055407180270206173c52a809917f209040ad80eb025a1d743f081670642494c11a83db016102662e780dd004e0aac34280991a0e2c1204cc6850132009c2c480dd0b9631ac6838b3514a21f9c63640e38b9631aa06ec099055603746358ad31676094c6a085cf14a903762c9802681330a8c013c009004e2b4a01bc099006d009e63e802701c631ac0cc808d0fea1eec63b9371068214bc004854501ea0372071cc7d004e002c0aa854f01c61a4c1758c5109ba07b403840e382020042013c00915a631f40138c6b1d12038a013c027050a153c00a815580122b4a013c591004e31ec0aa8c7d00162cec28482410c96198c4668dfd0ffe0f6c3b1816712420bec058415594aa31f40048b3b04162b4a013c00b026e2fe2010c2e502e205ac9d7807b02aa39440ed80270041051e1368d8882631ce452c8147051903ee06b81a881930b9407d406183fa0324030408d8cce023442a86630c92191c2c58cd2811b198c3238667011a07fc3e3408d8cce023415287ca811b04c4046820f03f502362be813103ee198c30c8617194e173c0468b7d068215443e1874500122b941fc82788263) (ReplayFast.packedGroup 6 0x4dc2e583cf075e050c01e8e2b00d2025c9b4807b0e9a1c9c7228b991ca2290201ec7f50e9a2c247228be48077000c715866f09d6032a01ccae50ed22d32018c591004f001c0138015001230d458080110062329c019c19503f500c601880110b423c443fa87f30ffe1cf43a687470ec620ac395804716f6192c0988bd8806312546534027804e0adc118802b96f6280c3788ca6804f0aac1188b00804b0b94133830d05ae322c0f98151017100762068b0680370fe4106400f86920052002c0091601000e001859b0009000e0058003002a003c1c08389000a1064770400f800a029400180151abe0df46ab40038006358c00d86411aae00540078d5306ee357c28c84b11a6a00143068d6b07ca352c11484bb0242114c09f8d3b01f634c2007c0031a6a190c0018d5700ba352c002867b0d02003c00e83c3009e0ef430a8d5f06b6009c01c8d3f1ab60f546a5801b000a17f43128681004a00ac6a385bb0d96014439b81ef1a9d00ae019801b000a17f431286290d06170c11c808313d607e40e38d3b0a1205dc0d04025803600142fe86830d0208044328217026605cc03b401d800634b46a580050bfa34fc01c8678801f16140024003802a00142fe8003001e0e141bd8ee11d42183477582291bb6392c33c8d8707723b741f081151c41003e00a800500763b243068ed907ca375c74f80050c1a3b641148e47022a387a001c01b0c8200747728ea1000614641e184bb1b0e048404f82091c95000e75086430d02003c3208ee1004a12c425d84530242376c0158edd07aa39b400181771c4100ae002867b0d02185400a802b00350096002867b0d021854321800f002a006c0128edd00570ef4069806304d600aa012c01b1c42142477080050cf61a0430a8ea1018e190c00780570bfa0e641ea92730c0e1e3c3c6832d24d607941cf83a11d7212f42d0807d04d500763218681001e0054002867b06fe007420c80fd1c5200943038eef00660cb41ee8e53006204a46f040319c523aa47698057003600142fe8e7b00621ae43608ebf0eca1cdc135823b07421b2c04385a103f23a3a012ce291d52006c321833b077a0ca40698dbb1ca609ac09784011d7d007600a837f004a190425884bb024200747548de1007a3bbc1de8d8f0e52394a01ec01506fe0f74754812108a639d400181771c51007600a837f004a006c1f580050c521a0c00e808313d6140a00ec3c30036190c00e868301e60f0c05883b50c8212ec090801b0962190c340800f000a12f427d812b044200f46bd8d8a807b02c4090805707ba381c3c284c71a3a05b46e48d6f02ee35c2012c01b000a188c3138efd07d610641da84730049006e00280a5003600142cd8015051600fc76b867b0c8200f201fc28b000a166c00d867b0c82358c01ec527096100ee7648ecd06fe354a01cc2251a85009e76980cf1a95006e23c8026800b006c035801501020012009c24115250016002801b002601ac00a804d0c8200e401d858b007a39d47148e53025e0244142812300160c7428480c4807b19ec2ff803d1c22383471a8091050a01bc6ce8527001500f6321812f14061904508864513123a247a6897c8073001400d80131da601ac00a804d0b1600e470880531c72369403386b90d76130499b823d1af205846f98dcb0166136c2434039844a00f42ff8ed30c4618a401c8e5d0092383402b8d9d1b8e396404c938e8073089402b86411bba024401c86b90d7e1b0414287010e6e048c037831d048e080c01f80931c6a35c470a82111b3a389471893011b3e05840c0403f9b8637b40ea8d9d1bd100f63208e751c52394c01e8091050a048c18e80651bc1001632086451612006c0098ed300d6013432186830cf6016c112803f063a0a7c195824d03760bcc39982531a3a35dc6ee8067000a00ec75586e90c9e1cec3a3828f271e383201fc04d003601ac009805b007e34e43228b09050a024432180a10a8a3462050c6411a5500fe00d80131da60134035805b044a04849c686c10e6e0924152803f0c8219145848643170a3a245bc403f8036004c769804d00d6016c1128121271a1b0439b8249040219043228643007e1914584801b00263b4c026806b00b60894090938d0d821cdc12486430142070468c40a18c8a3a74584405b9da639d4708805b00a6019c35c86c10d864b5439b877108c211a47338e7d01420a941d98e8104520f6c0898483032606ca050c6410c8a2c2469c82851b9605dc0948371023a28444ed811908fe192406f92a480b7384400a86830cf60c74195805300ce1b0436187370ee2120c2348e811cfa162c6ce4053807a38e201fcd17094a19043228b090c86345c029803f1986038c35c80c325c214cc755403f807600fc43b40538c86190468b8645161214b476180c30f862e143a282a5141a09f2025ca0f01ee32d2021c58b0029009e290800a802701ac69d80150b16355c03580430036357c6a1805b009a08940bf8d67004e354c06783d702ae00c43c88d4f002636746b54043804e006c34083c90036357c021806b002a01342c585ff1ad60fc431186291aa2012614b806e8087009c0258d4300d60054026801b1abe162c2ff8d6b0422351c0d68d53044a016c0678043027e355c6988d3b1a6a0f5c19780d701b9010e152806b002a013400d8d5f0b1617fc6b582111a8e)))) (q (q (ReplayFast.packedGroup 6 0x4a24025827104e900c603482e50c7a49f444481d90f460002014c04900b1000e33982e5006201a4014800305ca079c93e82db0c7616da001c0690052011417281470ce605ac6e082e7051200d493e80030086063402e85b3052a00ea022c04500aa0172034c50b008e017e26e801e80b30164017c04700bd001e3498007053e0bac0cb800905721a4c03a8019035639bc0174067801e0002030c0090021005624b801480bf135c038405d89b201c202cc3a500e1015e1d6807080ab0ec4038404b875201c2024c4f100e1011e0ac8070808b10fc0384043888201c2020c67100e100f60e0857f0003000468d402f800200ba01bc0011a4500ce00089c8805b000436f402b80023102013c0011a5500960008be6804300045c4401f800232da00ec0011a51006600081b711e6346a00bc001153d00460008b0a800b1354038400380fe01c2000cf4d00160074001800109ba01cc0384001800600440018591000a02343fa873d00022f944c382a50095000600e800300021a4c26e80710ce20512000c017011a1fcc3d087f50f9a1cf400e80030b2200145cc8a4b130e03dc26e85950afe27040388447089630e402f86f3100a30f42708000802f005c46380191481005e04687ff0ec61fec358877d0fea1d3439e801d000614240028255130e00dc01980f701f216542bf8015092a007c2278447002e059c6319253019a0f6c0e481f500ba0e3200bca95002e2a6200fc003011a1fd439e8005003a261c07b803d054a25f200ec0030b2200144848a67196a00745db8255003e02343fa87fb0ffe1c9c39e874d0f9a1ac43b189870afe32ac3798cb1053e302401b81670066318c92985d10bb20334663816503b61b1422b8e50803f0044001401d94ce000c2c88cb512120b042e580471812004400cc285011a1fec3ff86b10ec6318c9298167124208d40e740118b2a007a001c003194e002c0108027004a00440b78815000a000c5018b7b1022333a008c00b004a0b949608021004e001400180110056038417289030826073400e810d07660062012c0210006009478a802700160014549802b16f630d420f864b12ae3462012c0030042001415b802a80430a940018005004203dc5014021811a1fd439e8005130e09e412884dd00e201840018bd8800b00240128b09000a3d345728a1b0016008409b8acb007a00b42ca806c807b14f404684dd0ff601c43588edb18c500b62df853d0a9a00247a68a1b11222ab492b87ff0ec62484179829d019209940fd402180120094584800515ca00840048ae509320214152813a804300245828f4d1436199c3fa84dd0f9a01c40398ab90de60082000c07f26ba16fc29e8137000216542a68111103215fc00f810503d2045c0a9862f1a5e0a5a002c003000900960018591000900762e0856900b20322001cf4d0005001e175805680070254004802d004a00740018007050a023474487f50ff61ffc58487bb0e4e1e2c358876324a6318c490816702f2033411a83db1d12002c2848ab91116058c0b4814f02da35dc99b876d0ee2100c01e85e70c8e14b40208ec306ee05242ba403da6e207740228e50805b00240d340259496002450d8007011a1ffc3b187fb0d62007454e8025048a0c940668604804b00740048007011a1fd43a687ff0ec6000c5208255006e002c284873d130e009414287bb005a15140e281bd10e22a74019818b027a1fec35881b9007a012402a860103ae0fec0218a9480ab0074004808d0fea1cf40018a41130e00944388545038a06f43dd802d02821c940c786f7153a1d342ea8edf1c8a019c0a540498c06070c302403d806621c412a803703720504392817d0ece1bec19182c50336078c07b937114d60d3201bc2f9064605d41634033847e0bda016c531016a1542012c0f1023d0076016800314820074016802500121cf43dd8a1b130e2a64533844f26e100b6004800b003a03ac01287cd0f76000c5829371068237541cc846b1571009600580250832000c0e8859b0a9e02bc2214025803a19bc2de867501d6106400181d10b36153c057881c803b1fd404680068007002c0db80370066001c04687f50f7600242a7865b005a1704172820704ce19cc02a8025081e00741d38002805b0144133867305ca081c1a085510a5600b401e8049154a022c92e8ecb26d2009201bc037032a0024038806789ba047a019c00700660a6c08f4033806606da000c2e5000101966e0803480c749f494481d280b7070407f4003800617c202bc0030429014e00186e080a3000c0ef404f8006023a026c0030311012600183be808f000c3cf403f80062bca01ec003087900ee00180e48073000c6d9403180061a1a017cbe71616346c54f845d1a5100862bf8b02803f007c01380310016000c00882eb0b961e7c37081090c6a18ac319863700e207ac017822309ba0ef45f1809b033a041c2bd824e803f009c00f807109ba00ec3ff87630fea1d3439e872700123d3477b8031007232d45338ae5169a423c325800b01da04dc6048a5912ae2edc17980208077057c331401f804e14f401887d7075a3d340ca8139036a00ec21c8e0f0cc6009c29e80310fae0eb47a6819503b6172c004800b026e15fc1e783af028600f401f8ab915962ab400f8a1a807f002401880270a7a06543eb81db026a1fd41d68f4d0016) (q (ReplayFast.packedGroup 4 0x760018c3480370af40004019854e000200bc59d000100462c98000801b07044be40078b120002002c59900030004001c0070015000600480110016142400680010046095400d80050056007c00b824109ba015c6ca840703b61744085808902ce0c840df860302f21f8439387df017e3942000c01b0002000c0e080168007006c000802304aa00342e0800300324d349e2873b006e1a7432c8543003e137402b8dcf009a076c6b982f30f39006e004801b004500360048023001a006e00d8010801b00740048023000a005c0ee801104aa0034015803d0111003600e80370de61f343f0800d0055001600280268033000c00f8005004e01840128019004200cc01580171d26233c26e81db005a000402b8d94803300cc012815d00c10016005801f0012004400280190e821e1c26e8041009e164400093d5002d00662c8800100464d340e08019002d008e0018024800b001400f4019809e137402040058b22166c0334003800a017c00140058cfa01a42e080188007011c339800300f2027405380a90156008c0178053063d000e1728003028e0114002804300c9001602b805c800701a417280030c7218ec31680388007000c01482e5000a00bc02e863d00c60b62002c00300520b940348031000a1ebc6e0803524fa012c144403585ca) (ReplayFast.packedGroup 3 0x280c5bd801d1bea3d34009800080170064005800f001a03dc06d861f004d003600793d90f861d1400c801b13361da47a6800c8043005c00c801b0006008400a8029001e4f643e187451336112c94840298022006c50140259e9a298a010c0110032329c005c52d0016030c5a6400b9e9a299a001c02300222c04028800716060044580801715ca003c9ec87c30ec61ee43a38019155a193c00d8989002a007c010802500062ae41918fcf04b204a414740018016007c3a086b10c0a0fdc0004027888e11140778278804b0a7401040238046002a000cd610001008e34580008007000c189402180062b2a00fc66d0001))) (q (ReplayFast.packedGroup 2 0xfa000c0110032000c00f8023002e001401087530002002c0068b79169203dc007805b007e28ba006c00b0002008400280170022000c1298d190a5a030c01280f71bea4cd4007802708a1002e0008005002e004400c801b0006276c4cb89ff001e1de47a689788003008400b80110032006c001800b194e) (q (ReplayFast.packedGroup 1 0x2400880070006000465540038032006c00180011a262e04503800f1bea005407b87410e8613743c387970082114430d80050aae070454a40058046) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36624 : (runProg 6 (evenMask 217) (s36624,get4 s36624 0) p36624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h75 h78 h80 h84 h92 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36624 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z6886 u80 80),(R u1 Z4 1)⟩,⟨Z1076,Z4892,(R Z7701 u88 88),Z1076⟩,⟨Z2049,(R Z5612 u106 106),Z2049,Z2049⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6268 u99 99),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4283,(R Z7070 u80 80),(R Z270 u38 38)⟩,⟨(R u92 Z1326 92),(R (R Z5291 u63 63) u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2246,(R Z5754 u106 106),Z2246,Z2246⟩,⟨(R u126 Z3204 126),(R Z6446 u83 83),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4576 u106 106),(R (R Z7198 u75 75) u80 80),(R u78 Z467 78)⟩,⟨Z1565,(R (R Z5407 u63 63) u127 127),Z1565,Z1565⟩,⟨(R Z2450 u127 127),(R (R Z5846 u63 63) u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3472,Z6688,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z4787,(R Z7456 u80 80),(R u7 Z720 7)⟩,⟨Z1827,(R (R Z5502 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u116 Z2697 116),(R Z6060 u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3661,(R (R Z6792 u68 68) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3971 u63 63) u127 127),(R Z6909 u75 75),(R u65 Z23 65)⟩,⟨Z1129,(R Z5212 u106 106),Z7772,Z1129⟩,⟨Z2074,Z5632,Z2074,Z2074⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6322 u80 80) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4342,(R Z7099 u83 83),(R u71 Z320 71)⟩,⟨(R u92 Z1426 92),(R Z5317 u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2262,(R Z5775 u106 106),Z2262,Z2262⟩,⟨Z3322,(R (R Z6506 u88 88) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z546,Z4631,(R Z7233 u75 75),Z546⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),(R (R Z5867 u63 63) u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3521,(R Z6726 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z784 u14 14),Z4817,(R Z7485 u80 80),(R Z784 u14 14)⟩,⟨(R Z1894 u38 38),Z5527,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2719,(R Z6112 u80 80),Z2719,Z2719⟩,⟨Z3716,(R (R (R Z6811 u68 68) u83 83) u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4034,(R Z6959 u83 83),(R u1 Z40 1)⟩,⟨Z1197,(R (R Z5234 u63 63) u127 127),(R Z7823 u99 99),Z1197⟩,⟨(R u121 Z2128 121),(R (R Z5652 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6360 u82 82) u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4402,Z7140,(R u7 Z337 7)⟩,⟨Z1447,Z5344,Z1447,Z1447⟩,⟨(R u46 Z2299 46),Z5796,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3357,Z6584,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u80 80),Z4682,(R (R Z7274 u75 75) u99 99),(R (R (R Z594 u68 68) u75 75) u80 80)⟩,⟨Z1712,(R Z5466 u106 106),Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R (R Z5976 u68 68) u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z6745 u68 68),Z3568,Z3568⟩⟩,⟨⟨Z882,(R (R Z4837 u63 63) u127 127),(R (R Z7548 u82 82) u99 99),Z882⟩,⟨(R u102 Z1962 102),(R (R Z5558 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6172 u75 75),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3782,(R (R Z6835 u68 68) u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z159,Z4226,(R (R Z7039 u75 75) u82 82),Z159⟩,⟨(R u121 Z1268 121),(R Z5273 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2209,(R (R Z5686 u63 63) u127 127),Z2209,Z2209⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6404 u83 83),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4482,Z7164,(R u1 Z402 1)⟩,⟨(R u126 Z1533 126),(R Z5379 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,Z5823,Z2401,Z2401⟩,⟨Z3417,(R Z6634 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4730 u63 63) u127 127),(R (R (R Z7404 u80 80) u82 82) u99 99),(R u78 Z683 78)⟩,⟨Z1770,Z5484,Z1770,Z1770⟩,⟨(R Z2611 u82 82),(R Z6012 u68 68),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3617,(R (R Z6764 u68 68) u80 80),Z3617,Z3617⟩⟩,⟨⟨Z1044,Z4868,(R (R Z7613 u83 83) u99 99),Z1044⟩,⟨(R u7 Z1993 7),Z5581,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,(R Z6214 u75 75),Z2848,Z2848⟩,⟨Z3827,(R (R Z6863 u68 68) u99 99),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3895,(R Z6890 u88 88),(R u1 Z11 1)⟩,⟨Z1088,Z4898,(R Z7708 u88 88),Z1088⟩,⟨Z2055,(R (R (R Z5616 u63 63) u106 106) u127 127),Z2055,Z2055⟩,⟨Z2907,Z6284,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z290 78),Z4306,(R Z7076 u80 80),(R u78 Z290 78)⟩,⟨Z1358,Z5295,Z1358,Z1358⟩,⟨Z2250,(R Z5758 u106 106),Z2250,Z2250⟩,⟨(R u126 Z3301 126),Z6464,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z483 78),(R (R (R Z4585 u63 63) u106 106) u127 127),(R (R (R Z7204 u75 75) u82 82) u88 88),(R u78 Z483 78)⟩,⟨Z1581,(R (R Z5416 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2454,Z5850,Z2454,Z2454⟩,⟨Z3489,Z6708,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4798 u63 63) u127 127),(R Z7463 u80 80),(R u71 Z745 71)⟩,⟨Z1836,(R (R Z5508 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6076 u99 99),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3668,(R (R Z6797 u68 68) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3990,(R Z6916 u75 75),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z5216,Z7783,(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5636,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R Z6330 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4350,(R Z7104 u83 83),(R u71 Z325 71)⟩,⟨(R u92 Z1430 92),Z5321,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2278,(R Z5780 u106 106),Z2278,Z2278⟩,⟨Z3326,(R Z6514 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z551,Z4642,(R (R Z7243 u75 75) u88 88),Z551⟩,⟨(R u92 Z1639 92),Z5440,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z5871 u63 63) u127 127),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3530,(R (R Z6731 u68 68) u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z819 1),Z4822,(R (R Z7500 u82 82) u83 83),(R u1 Z819 1)⟩,⟨(R u102 Z1902 102),(R Z5543 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6124,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3750,(R (R Z6815 u68 68) u83 83),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4046 u63 63) u127 127),(R Z6968 u83 83),(R u1 Z44 1)⟩,⟨(R Z1205 u20 20),Z5242,Z7843,(R Z1205 u20 20)⟩,⟨(R u46 Z2147 46),(R Z5666 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3021 57),(R Z6372 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4418 u63 63) u127 127),Z7148,(R u7 Z341 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5349,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2306,Z5802,Z2306,Z2306⟩,⟨Z3375,(R Z6602 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z620 u14 14),Z4695,(R Z7283 u75 75),(R Z620 u14 14)⟩,⟨Z1726,(R Z5470 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z5984 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R (R (R Z6750 u68 68) u75 75) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z886 u20 20),Z4842,(R Z7561 u82 82),(R Z886 u20 20)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5566,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 Z2813 126),(R (R Z6180 u75 75) u82 82),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3789,(R (R Z6849 u68 68) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4239,(R Z7045 u75 75),(R Z166 u20 20)⟩,⟨(R u121 Z1276 121),Z5277,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z5696,Z2216,Z2216⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z6416 u83 83),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R Z7180 u75 75),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),Z5383,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u63 63),(R (R Z5827 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3427,(R Z6644 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4770,(R (R Z7415 u80 80) u83 83),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1782,Z5488,Z1782,Z1782⟩,⟨Z2630,(R Z6020 u68 68),Z2630,Z2630⟩,⟨Z3633,(R Z6773 u68 68),Z3633,Z3633⟩⟩,⟨⟨Z1054,Z4873,(R Z7619 u83 83),Z1054⟩,⟨(R u71 Z2007 71),(R Z5588 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,(R Z6222 u75 75),Z2854,Z2854⟩,⟨Z3832,(R (R Z6868 u68 68) u99 99),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3927,Z6895,(R u1 Z15 1)⟩,⟨Z1110,(R (R Z4903 u63 63) u127 127),(R (R Z7714 u88 88) u99 99),Z1110⟩,⟨(R u102 Z2059 102),Z5621,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z2916 116),(R (R Z6298 u80 80) u83 83),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4312 u63 63) u127 127),(R Z7081 u80 80),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),Z5301,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,(R Z5764 u106 106),Z2254,Z2254⟩,⟨(R u126 Z3305 126),Z6476,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z499,Z4594,(R (R Z7211 u75 75) u82 82),Z499⟩,⟨Z1600,Z5423,Z1600,Z1600⟩,⟨(R u46 Z2467 46),Z5854,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3498,(R (R Z6716 u68 68) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z764,Z4805,(R (R Z7468 u80 80) u99 99),Z764⟩,⟨(R Z1844 u52 52),Z5515,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6086,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3691,(R (R Z6801 u68 68) u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,(R (R Z6935 u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R (R Z5221 u63 63) u127 127),(R Z7797 u99 99),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5640,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z6338 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4365 u63 63) u127 127),(R Z7111 u99 99),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5330 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2289 u106 106),(R (R (R Z5785 u63 63) u106 106) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3335,(R Z6524 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z559,Z4649,(R Z7262 u75 75),Z559⟩,⟨(R u1 Z1666 1),Z5448,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z5958 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R (R Z6735 u68 68) u83 83),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z827 1),(R Z4828 u106 106),(R Z7534 u82 82),(R u1 Z827 1)⟩,⟨Z1914,(R Z5547 u106 106),Z1914,Z1914⟩,⟨Z2761,Z6136,Z2761,Z2761⟩,⟨Z3757,(R (R Z6822 u68 68) u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4194,(R Z7002 u99 99),(R u65 Z70 65)⟩,⟨Z1235,Z5254,Z1235,Z1235⟩,⟨(R Z2160 u58 58),(R (R (R Z5671 u63 63) u106 106) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3034 57),(R Z6380 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4434,(R Z7153 u99 99),(R u71 Z364 71)⟩,⟨Z1481,Z5355,Z1481,Z1481⟩,⟨Z2336,Z5807,Z2336,Z2336⟩,⟨Z3384,Z6614,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4707 u63 63) u127 127),(R Z7299 u80 80),(R u78 Z628 78)⟩,⟨(R u102 Z1739 102),Z5474,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5996 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3594,(R (R Z6755 u68 68) u75 75),Z3594,Z3594⟩⟩,⟨⟨Z932,(R Z4859 u106 106),(R Z7601 u83 83),Z932⟩,⟨(R (R u102 Z1976 102) u110 110),Z5570,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2825,(R (R Z6190 u75 75) u88 88),Z2825,Z2825⟩,⟨Z3806,(R Z6853 u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4249 u63 63) u127 127),(R Z7049 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1282,Z5282,Z1282,Z1282⟩,⟨(R Z2238 u75 75),(R (R Z5701 u63 63) u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6426 u83 83),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z450,(R Z4554 u106 106),(R Z7185 u75 75),Z450⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5394,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2429,Z5833,Z2429,Z2429⟩,⟨Z3441,Z6656,Z3441,Z3441⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4777,(R (R Z7420 u80 80) u83 83),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1790,Z5492,Z1790,Z1790⟩,⟨(R Z2634 u52 52),(R Z6042 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3645,(R (R (R Z6782 u68 68) u80 80) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z1062,Z4879,(R (R Z7636 u88 88) u99 99),Z1062⟩,⟨(R u71 Z2019 71),Z5593,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2872 u127 127),(R Z6236 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z3854,(R Z6873 u68 68),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3951,Z6900,(R u65 Z19 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5201,(R Z7727 u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u102 Z2070 102),Z5626,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2941 57),(R (R Z6306 u80 80) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4330 u106 106),(R Z7090 u82 82),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5309 u63 63) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2258,(R Z5771 u106 106),Z2258,Z2258⟩,⟨Z3318,Z6492,Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R Z4618 u63 63) u127 127),(R (R (R Z7220 u75 75) u83 83) u99 99),Z514⟩,⟨(R Z1604 u127 127),(R (R Z5430 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2485,(R (R Z5861 u63 63) u127 127),Z2485,Z2485⟩,⟨Z3505,(R (R Z6720 u68 68) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R Z779 u14 14),Z4811,(R Z7474 u80 80),(R Z779 u14 14)⟩,⟨Z1871,(R (R Z5520 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6100,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3708,(R (R Z6806 u68 68) u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,(R Z6941 u80 80),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z5227,Z7804,(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R (R Z5646 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),(R (R Z6350 u82 82) u83 83),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4383 u106 106),(R Z7122 u88 88),(R u71 Z333 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5339 u63 63) u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2293,Z5790,Z2293,Z2293⟩,⟨Z3351,(R Z6574 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z570 u28 28),Z4658,(R Z7269 u75 75),(R Z570 u28 28)⟩,⟨(R u1 Z1675 1),Z5452,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2525 57),(R Z5968 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3551,(R (R Z6741 u68 68) u99 99),Z3551,Z3551⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z4832,(R Z7541 u82 82),(R (R Z859 u82 82) u83 83)⟩,⟨(R u102 Z1954 102),Z5553,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2769,Z6148,Z2769,Z2769⟩,⟨Z3775,(R (R Z6831 u68 68) u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4215 u106 106),Z7013,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5269 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5676,Z2198,Z2198⟩,⟨(R u121 Z3059 121),(R Z6390 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4466 u63 63) u127 127),Z7158,(R u1 Z392 1)⟩,⟨Z1496,(R Z5375 u106 106),Z1496,Z1496⟩,⟨(R Z2346 u110 110),(R (R Z5815 u63 63) u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3390,Z6626,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4719 u63 63) u127 127),(R Z7379 u99 99),(R u78 Z635 78)⟩,⟨(R u102 Z1757 102),Z5479,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6004 u68 68) u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3613,(R (R Z6759 u68 68) u75 75),Z3613,Z3613⟩⟩,⟨⟨(R Z942 u20 20),(R Z4864 u106 106),(R Z7608 u83 83),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2831,(R Z6204 u75 75),Z2831,Z2831⟩,⟨Z3823,(R Z6858 u68 68),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4266,Z7063,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5286,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2242,Z5705,Z2242,Z2242⟩,⟨(R u126 Z3199 126),(R Z6434 u83 83),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z460,(R Z4567 u106 106),(R (R Z7193 u75 75) u80 80),Z460⟩,⟨Z1556,Z5398,Z1556,Z1556⟩,⟨Z2438,Z5839,Z2438,Z2438⟩,⟨Z3447,Z6670,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),Z4781,(R (R (R Z7437 u80 80) u88 88) u99 99),(R u7 Z713 7)⟩,⟨Z1820,Z5496,Z1820,Z1820⟩,⟨(R u116 Z2644 116),(R Z6050 u83 83),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3653,(R (R Z6787 u68 68) u80 80),Z3653,Z3653⟩⟩,⟨⟨Z1072,(R (R Z4888 u63 63) u127 127),(R Z7660 u99 99),Z1072⟩,⟨Z2035,(R (R Z5597 u63 63) u127 127),Z2035,Z2035⟩,⟨(R Z2876 u127 127),(R Z6250 u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3861,(R Z6878 u68 68),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z6887 u82 82),(R u1 Z5 1)⟩,⟨Z1077,(R (R Z4893 u63 63) u127 127),(R Z7704 u88 88),Z1077⟩,⟨(R Z2052 u38 38),(R Z5613 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6272,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u102 Z286 102),Z4290,(R (R Z7071 u80 80) u88 88),(R u102 Z286 102)⟩,⟨(R Z1339 u82 82),Z5292,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2247,(R Z5755 u106 106),Z2247,Z2247⟩,⟨(R u126 Z3206 126),(R Z6448 u83 83),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4578 u106 106),(R (R Z7199 u75 75) u80 80),(R u78 Z472 78)⟩,⟨Z1574,(R (R Z5411 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2451 u127 127),Z5847,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3473,Z6690,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),(R Z4789 u106 106),(R Z7457 u80 80),(R u7 Z722 7)⟩,⟨Z1829,(R (R Z5505 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u116 Z2698 116),Z6068,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3663,(R (R (R Z6793 u68 68) u82 82) u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3982,(R (R Z6910 u75 75) u99 99),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),Z5213,(R Z7777 u99 99),(R u7 Z1132 7)⟩,⟨Z2076,Z5633,Z2076,Z2076⟩,⟨(R u121 Z2949 121),(R (R Z6324 u80 80) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4345,(R (R Z7100 u83 83) u99 99),(R u71 Z321 71)⟩,⟨(R u92 Z1427 92),Z5318,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2273,(R Z5776 u106 106),Z2273,Z2273⟩,⟨Z3323,(R (R Z6508 u88 88) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z547,Z4635,(R Z7234 u75 75),Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z5868 u63 63) u127 127),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3522,(R Z6727 u68 68),Z3522,Z3522⟩⟩,⟨⟨Z811,Z4819,(R (R Z7489 u82 82) u83 83),Z811⟩,⟨Z1897,Z5529,Z1897,Z1897⟩,⟨Z2732,(R Z6114 u82 82),Z2732,Z2732⟩,⟨Z3718,(R (R Z6812 u68 68) u83 83),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4038,(R (R Z6964 u83 83) u99 99),(R u1 Z41 1)⟩,⟨Z1198,(R Z5237 u106 106),(R Z7827 u99 99),Z1198⟩,⟨(R Z2131 u106 106),(R Z5663 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6366 u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4407,(R Z7145 u99 99),(R u7 Z338 7)⟩,⟨Z1461,Z5345,Z1461,Z1461⟩,⟨(R u46 Z2300 46),Z5798,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3359,Z6588,Z3359,Z3359⟩⟩,⟨⟨Z599,Z4683,(R (R Z7275 u75 75) u99 99),Z599⟩,⟨Z1714,(R Z5467 u106 106),Z1714,Z1714⟩,⟨(R u121 Z2544 121),(R (R Z5978 u68 68) u83 83),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,(R Z6747 u68 68),Z3569,Z3569⟩⟩,⟨⟨Z883,(R Z4839 u106 106),(R (R Z7549 u82 82) u99 99),Z883⟩,⟨(R u102 Z1963 102),Z5559,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2807 126),(R (R Z6174 u75 75) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3783,(R (R Z6836 u68 68) u88 88),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4230,(R (R Z7040 u75 75) u83 83),(R Z162 u20 20)⟩,⟨(R u121 Z1270 121),(R Z5274 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z5691,Z2210,Z2210⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6406 u83 83) u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4486,Z7166,(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R Z5380 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z5824,Z2402,Z2402⟩,⟨Z3422,(R Z6636 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4731 u63 63) u127 127),(R (R Z7406 u80 80) u82 82),(R u78 Z684 78)⟩,⟨Z1771,Z5485,Z1771,Z1771⟩,⟨Z2613,(R Z6014 u68 68),Z2613,Z2613⟩,⟨Z3619,(R (R Z6768 u68 68) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z1046,Z4869,(R (R Z7614 u83 83) u99 99),Z1046⟩,⟨(R u7 Z1995 7),(R (R Z5583 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2849 u63 63),(R Z6216 u75 75),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3828,(R (R Z6864 u68 68) u99 99),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3907,Z6892,(R u1 Z12 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4900 u63 63) u127 127),(R Z7709 u88 88),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2056 u38 38),Z5618,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u116 Z2909 116),Z6292,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4309 u63 63) u127 127),(R Z7077 u80 80),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1361,Z5296,Z1361,Z1361⟩,⟨Z2251,(R Z5759 u106 106),Z2251,Z2251⟩,⟨(R u126 Z3302 126),(R Z6468 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4586 u63 63) u106 106) u127 127),(R (R Z7207 u75 75) u82 82),(R Z490 u106 106)⟩,⟨Z1582,(R (R Z5417 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2459,(R (R Z5851 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3491,(R Z6713 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),Z4801,(R Z7464 u80 80),(R u71 Z746 71)⟩,⟨(R Z1839 u52 52),Z5509,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6078,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3670,(R (R Z6798 u68 68) u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3994,(R Z6925 u99 99),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z5217,Z7787,(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R (R Z5637 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),(R Z6332 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4357,(R Z7106 u83 83),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5324,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2285,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2285,Z2285⟩,⟨Z3327,(R Z6516 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z553,(R (R Z4645 u63 63) u127 127),(R (R Z7244 u75 75) u88 88),Z553⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5442 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2507,(R (R Z5872 u63 63) u127 127),Z2507,Z2507⟩,⟨Z3531,(R Z6732 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z821 1),Z4823,(R (R Z7505 u82 82) u99 99),(R u1 Z821 1)⟩,⟨(R u102 Z1903 102),(R Z5544 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6126 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3753,(R (R Z6817 u68 68) u83 83),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4047 u63 63) u127 127),(R (R Z6985 u88 88) u99 99),(R u1 Z45 1)⟩,⟨Z1206,(R (R Z5246 u63 63) u127 127),Z7845,Z1206⟩,⟨(R u46 Z2149 46),(R Z5668 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3022 57),(R (R Z6374 u82 82) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4419 u63 63) u127 127),Z7149,(R u7 Z342 7)⟩,⟨(R Z1473 u61 61),(R (R Z5351 u63 63) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2310,Z5803,Z2310,Z2310⟩,⟨Z3376,(R Z6604 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z621 u14 14),Z4698,(R Z7284 u75 75),(R Z621 u14 14)⟩,⟨Z1732,(R Z5471 u106 106),Z1732,Z1732⟩,⟨(R u121 Z2551 121),(R (R Z5986 u68 68) u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R (R (R Z6751 u68 68) u75 75) u83 83),Z3589,Z3589⟩⟩,⟨⟨(R Z887 u20 20),Z4845,(R (R Z7579 u83 83) u88 88),(R Z887 u20 20)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5567,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6182 u75 75) u83 83),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3801,(R Z6850 u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4240,(R (R Z7046 u75 75) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z5278,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R (R Z5697 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u92 Z3116 92),(R Z6420 u83 83),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4509 u63 63) u127 127),(R (R Z7181 u75 75) u99 99),(R u65 Z431 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5384,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2426 u63 63),Z5829,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3428,(R Z6650 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4772,(R (R (R Z7416 u80 80) u83 83) u99 99),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1787,Z5489,Z1787,Z1787⟩,⟨Z2631,(R Z6026 u68 68),Z2631,Z2631⟩,⟨Z3635,(R Z6774 u68 68),Z3635,Z3635⟩⟩,⟨⟨Z1056,Z4874,(R Z7623 u83 83),Z1056⟩,⟨(R u71 Z2012 71),Z5589,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,(R Z6224 u75 75),Z2855,Z2855⟩,⟨Z3833,(R Z6869 u68 68),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3935 u106 106),Z6896,(R u1 Z16 1)⟩,⟨Z1112,Z5193,(R (R Z7715 u88 88) u99 99),Z1112⟩,⟨(R u102 Z2067 102),Z5622,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u116 Z2921 116),(R (R Z6300 u80 80) u83 83),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4319,(R (R Z7082 u82 82) u83 83),(R u7 Z308 7)⟩,⟨(R u92 Z1368 92),(R (R Z5302 u63 63) u127 127),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2255,(R (R (R Z5767 u63 63) u106 106) u127 127),Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z6480,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z500,Z4602,(R (R Z7212 u75 75) u82 82),Z500⟩,⟨(R Z1601 u127 127),Z5424,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u46 Z2469 46),(R (R Z5856 u63 63) u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3500,(R (R Z6717 u68 68) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z768,Z4806,(R (R Z7469 u80 80) u99 99),Z768⟩,⟨(R u116 Z1858 116),Z5516,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6090,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3694,(R (R Z6802 u68 68) u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4010 u106 106),(R Z6938 u80 80),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z5223,(R Z7798 u99 99),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z5641,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2958 121),(R Z6340 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4366 u63 63) u127 127),Z7113,(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5331,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2290 u106 106),(R Z5786 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3337,(R Z6530 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z561,Z4650,(R (R Z7265 u75 75) u99 99),Z561⟩,⟨(R u1 Z1668 1),Z5449,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2516 57),(R Z5960 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R (R Z6737 u68 68) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z828 1),Z4829,(R Z7535 u82 82),(R u1 Z828 1)⟩,⟨Z1923,(R Z5548 u106 106),Z1923,Z1923⟩,⟨Z2764,Z6138,Z2764,Z2764⟩,⟨Z3760,(R Z6824 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4199,Z7005,(R (R Z87 u68 68) u82 82)⟩,⟨(R u57 Z1239 57),Z5256,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5672,Z2189,Z2189⟩,⟨(R u121 Z3047 121),(R Z6382 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z4450,(R Z7154 u99 99),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1485,(R (R Z5362 u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2342 u110 110),(R (R Z5810 u63 63) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3385,Z6616,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z629 78),Z4711,(R (R Z7300 u80 80) u99 99),(R u78 Z629 78)⟩,⟨(R u102 Z1744 102),Z5475,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5998 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3609,(R (R Z6756 u68 68) u75 75),Z3609,Z3609⟩⟩,⟨⟨Z935,(R Z4861 u106 106),(R Z7604 u83 83),Z935⟩,⟨Z1977,(R (R Z5571 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2826,(R (R Z6192 u75 75) u88 88),Z2826,Z2826⟩,⟨Z3809,(R Z6855 u68 68),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4250 u63 63) u127 127),(R Z7050 u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨(R (R Z2239 u75 75) u99 99),Z5702,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6428 u83 83),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z454,(R Z4558 u106 106),(R (R (R Z7188 u75 75) u80 80) u82 82),Z454⟩,⟨Z1553,Z5395,Z1553,Z1553⟩,⟨Z2431,(R (R Z5834 u63 63) u127 127),Z2431,Z2431⟩,⟨Z3443,Z6660,Z3443,Z3443⟩⟩,⟨⟨Z705,Z4778,(R (R Z7427 u80 80) u99 99),Z705⟩,⟨Z1791,(R (R Z5493 u63 63) u127 127),Z1791,Z1791⟩,⟨(R Z2635 u52 52),(R Z6044 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,(R (R Z6784 u68 68) u80 80),Z3647,Z3647⟩⟩,⟨⟨Z1064,(R (R Z4882 u63 63) u127 127),(R Z7640 u88 88),Z1064⟩,⟨(R u71 Z2023 71),Z5594,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2873 u127 127),(R Z6242 u83 83),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3858,(R Z6874 u68 68),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3955,(R (R Z6902 u75 75) u80 80),(R u65 Z20 65)⟩,⟨(R Z1126 u88 88),(R (R Z5207 u63 63) u127 127),(R Z7729 u88 88),(R Z1126 u88 88)⟩,⟨(R u102 Z2071 102),Z5627,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2945 57),(R (R Z6308 u80 80) u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4331 u106 106),(R Z7092 u82 82),(R u7 Z317 7)⟩,⟨(R u92 Z1423 92),Z5310,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2259,(R Z5772 u106 106),Z2259,Z2259⟩,⟨Z3319,(R Z6498 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z515,Z4622,(R (R Z7222 u75 75) u83 83),Z515⟩,⟨(R Z1605 u127 127),Z5431,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2486,(R (R Z5862 u63 63) u127 127),Z2486,Z2486⟩,⟨Z3506,(R Z6723 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4812 u63 63) u127 127),(R Z7479 u80 80),(R Z780 u14 14)⟩,⟨Z1885,(R Z5522 u106 106),Z1885,Z1885⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6102 u75 75),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3712,(R (R (R Z6807 u68 68) u83 83) u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R Z6942 u80 80),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),Z5230,Z7808,(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z5648,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),(R (R Z6352 u82 82) u83 83),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4386,(R Z7123 u88 88),Z334⟩,⟨(R u92 Z1439 92),Z5340,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2294 u106 106),Z5792,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3352,(R Z6576 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z571 u28 28),Z4666,(R Z7271 u75 75),(R Z571 u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R (R Z5970 u68 68) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6742 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z871,Z4833,(R Z7543 u82 82),Z871⟩,⟨(R u102 Z1956 102),Z5554,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2770,Z6150,Z2770,Z2770⟩,⟨Z3776,(R (R (R Z6832 u68 68) u88 88) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4218,Z7023,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5270 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z5678,Z2204,Z2204⟩,⟨(R u121 Z3060 121),(R Z6392 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4467 u63 63) u127 127),Z7160,(R u1 Z396 1)⟩,⟨Z1497,(R Z5376 u106 106),Z1497,Z1497⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5816 u63 63) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3412,Z6628,Z3412,Z3412⟩⟩,⟨⟨Z641,Z4722,(R (R (R Z7398 u80 80) u82 82) u83 83),Z641⟩,⟨(R Z1762 u106 106),(R (R Z5480 u63 63) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2587 116),(R Z6006 u68 68),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3614,(R (R Z6760 u68 68) u75 75),Z3614,Z3614⟩⟩,⟨⟨Z1023,(R Z4865 u106 106),(R Z7609 u83 83),Z1023⟩,⟨(R u7 Z1987 7),Z5577,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,(R (R Z6206 u75 75) u99 99),Z2832,Z2832⟩,⟨Z3824,(R Z6859 u68 68),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z247,(R Z4274 u106 106),Z7065,Z247⟩,⟨(R (R Z1312 u28 28) u58 58),Z5288,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2243,(R (R Z5706 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u126 Z3200 126),(R Z6436 u83 83),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4570 u106 106),(R (R Z7194 u75 75) u80 80),(R Z461 u14 14)⟩,⟨Z1558,Z5399,Z1558,Z1558⟩,⟨Z2440,Z5840,Z2440,Z2440⟩,⟨Z3469,Z6672,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),Z4782,(R (R Z7439 u80 80) u88 88),(R u7 Z714 7)⟩,⟨Z1822,(R (R Z5498 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R Z2665 u83 83) u99 99),(R Z6052 u83 83),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩,⟨Z3654,(R (R Z6788 u68 68) u80 80),Z3654,Z3654⟩⟩,⟨⟨Z1073,Z4889,Z7663,Z1073⟩,⟨Z2036,(R Z5608 u106 106),Z2036,Z2036⟩,⟨(R Z2877 u127 127),(R Z6252 u88 88),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3862,(R Z6880 u68 68),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R Z6888 u83 83),(R u1 Z6 1)⟩,⟨Z1079,Z4894,(R (R Z7705 u88 88) u99 99),Z1079⟩,⟨(R Z2053 u38 38),(R Z5614 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6276,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4291,(R Z7074 u80 80),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1341,Z5293,Z1341,Z1341⟩,⟨Z2248,(R Z5756 u106 106),Z2248,Z2248⟩,⟨(R u126 Z3208 126),(R Z6452 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4579 u106 106),(R (R (R Z7202 u75 75) u82 82) u83 83),(R u78 Z477 78)⟩,⟨(R Z1579 u63 63),(R (R Z5414 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2452 u127 127),Z5848,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3475,Z6700,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z723 7),Z4790,(R (R Z7461 u80 80) u99 99),(R u7 Z723 7)⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6072,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3665,(R (R Z6794 u68 68) u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3983,(R Z6912 u75 75),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z5214,(R Z7778 u99 99),(R u7 Z1135 7)⟩,⟨Z2081,Z5634,Z2081,Z2081⟩,⟨(R u121 Z2951 121),(R Z6326 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4346,(R Z7101 u83 83),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5319,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2274,(R Z5777 u106 106),Z2274,Z2274⟩,⟨Z3324,(R Z6510 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z548,Z4638,(R (R Z7240 u75 75) u88 88),Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u110 110),Z5869,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3524,(R Z6728 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),Z4820,(R (R (R Z7494 u82 82) u83 83) u99 99),(R u1 Z814 1)⟩,⟨(R u102 Z1899 102),(R (R Z5531 u63 63) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2735,(R Z6118 u83 83),Z2735,Z2735⟩,⟨Z3722,(R (R Z6813 u68 68) u83 83),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4039,(R Z6965 u83 83),(R u1 Z42 1)⟩,⟨Z1202,Z5238,(R Z7829 u99 99),Z1202⟩,⟨(R u46 Z2141 46),(R Z5664 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6368 u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4411,Z7146,(R u7 Z339 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5346,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z5799,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3372,Z6592,Z3372,Z3372⟩⟩,⟨⟨Z615,Z4686,(R Z7278 u75 75),Z615⟩,⟨Z1715,(R Z5468 u106 106),Z1715,Z1715⟩,⟨(R u121 Z2547 121),(R (R Z5980 u68 68) u83 83),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R (R Z6748 u68 68) u75 75),Z3570,Z3570⟩⟩,⟨⟨Z884,Z4840,(R Z7557 u82 82),Z884⟩,⟨(R u102 Z1966 102),Z5563,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2809 126),(R (R Z6176 u75 75) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3784,(R (R Z6838 u68 68) u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z163,Z4234,(R Z7041 u75 75),Z163⟩,⟨(R u121 Z1271 121),(R Z5275 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R (R Z5692 u63 63) u127 127),Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6408 u83 83) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,Z7167,(R u65 Z421 65)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R (R Z5381 u63 63) u106 106) u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2414,Z5825,Z2414,Z2414⟩,⟨Z3424,(R Z6638 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4732 u63 63) u127 127),(R (R Z7407 u80 80) u82 82),(R u78 Z686 78)⟩,⟨Z1773,Z5486,Z1773,Z1773⟩,⟨Z2625,(R Z6016 u68 68),Z2625,Z2625⟩,⟨Z3620,(R Z6771 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z1049,Z4870,(R (R Z7615 u83 83) u99 99),Z1049⟩,⟨(R u7 Z1996 7),(R (R Z5585 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u63 63),(R Z6218 u75 75),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3829,(R (R Z6865 u68 68) u99 99),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3915,Z6893,(R u1 Z13 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4901,(R (R Z7712 u88 88) u99 99),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2057 102),Z5619,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u116 Z2910 116),(R (R Z6294 u80 80) u82 82),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4310 u63 63) u127 127),(R Z7078 u80 80),(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1363 u28 28),(R (R Z5297 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,(R (R (R Z5760 u63 63) u106 106) u127 127),Z2252,Z2252⟩,⟨(R u126 Z3303 126),Z6472,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z496,(R (R (R Z4587 u63 63) u106 106) u127 127),(R (R (R Z7208 u75 75) u82 82) u99 99),Z496⟩,⟨Z1590,(R Z5421 u106 106),Z1590,Z1590⟩,⟨Z2461,(R (R Z5852 u63 63) u127 127),Z2461,Z2461⟩,⟨Z3493,(R (R Z6714 u68 68) u75 75),Z3493,Z3493⟩⟩,⟨⟨(R u71 Z751 71),(R Z4803 u106 106),(R Z7465 u80 80),(R u71 Z751 71)⟩,⟨(R Z1842 u52 52),(R Z5511 u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2703 116),Z6080,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3689,(R (R (R Z6799 u68 68) u82 82) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3995,(R (R Z6932 u80 80) u82 82),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z5218,Z7791,(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z5638,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),(R Z6334 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4358,(R Z7107 u88 88),(R u71 Z327 71)⟩,⟨(R u92 Z1432 92),(R (R Z5326 u63 63) u127 127),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2286,(R Z5783 u106 106),Z2286,Z2286⟩,⟨Z3328,(R Z6518 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z555,(R (R Z4646 u63 63) u127 127),(R (R Z7258 u75 75) u99 99),Z555⟩,⟨Z1659,(R Z5444 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z5954 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R (R Z6733 u68 68) u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4825 u63 63) u127 127),(R (R (R Z7515 u82 82) u88 88) u99 99),(R u1 Z823 1)⟩,⟨(R u102 Z1905 102),(R Z5545 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2748,(R Z6128 u88 88),Z2748,Z2748⟩,⟨Z3754,(R (R Z6818 u68 68) u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4190,(R Z6988 u88 88),(R u65 Z66 65)⟩,⟨(R Z1207 u20 20),(R Z5248 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2151,(R Z5669 u106 106),Z2151,Z2151⟩,⟨(R u57 Z3032 57),(R (R Z6376 u82 82) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4422,Z7151,(R u7 Z343 7)⟩,⟨Z1475,(R Z5353 u106 106),Z1475,Z1475⟩,⟨(R Z2321 u61 61),Z5804,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,Z6610,Z3378,Z3378⟩⟩,⟨⟨(R Z623 u14 14),Z4702,(R Z7287 u75 75),(R Z623 u14 14)⟩,⟨(R Z1734 u38 38),(R (R (R Z5472 u63 63) u106 106) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2556,(R (R Z5988 u68 68) u88 88),Z2556,Z2556⟩,⟨Z3591,(R (R Z6752 u68 68) u75 75),Z3591,Z3591⟩⟩,⟨⟨(R Z888 u20 20),Z4847,(R (R (R Z7581 u83 83) u88 88) u99 99),(R Z888 u20 20)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5568,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z2816 126),(R (R Z6184 u75 75) u83 83),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3803,(R Z6851 u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4242,(R Z7047 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5279,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u99 99),Z5698,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u116 (R u92 Z3117 92) 116),(R (R Z6422 u83 83) u99 99),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨Z440,(R (R Z4510 u63 63) u127 127),(R Z7183 u75 75),Z440⟩,⟨(R u126 Z1544 126),(R (R Z5389 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2427 u63 63),(R (R Z5831 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3430,(R Z6652 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4774 u106 106),(R (R Z7418 u80 80) u83 83),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1788,Z5490,Z1788,Z1788⟩,⟨Z2632,(R Z6028 u68 68),Z2632,Z2632⟩,⟨Z3642,(R (R (R Z6779 u68 68) u80 80) u82 82),Z3642,Z3642⟩⟩,⟨⟨Z1058,(R (R Z4875 u63 63) u127 127),(R Z7627 u83 83),Z1058⟩,⟨(R u71 Z2013 71),Z5590,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,(R Z6230 u75 75),Z2863,Z2863⟩,⟨Z3835,(R Z6870 u68 68),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3939,Z6897,(R u1 Z17 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5198 u106 106),(R Z7719 u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u102 Z2068 102),(R (R Z5624 u63 63) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2928 u88 88),(R Z6302 u80 80),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u7 Z314 7),Z4322,(R (R Z7084 u82 82) u88 88),(R u7 Z314 7)⟩,⟨(R u92 Z1374 92),(R (R Z5306 u63 63) u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2256,(R Z5768 u106 106),Z2256,Z2256⟩,⟨(R Z3315 u127 127),Z6482,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z503,Z4610,(R (R (R Z7216 u75 75) u83 83) u88 88),Z503⟩,⟨(R Z1602 u127 127),Z5425,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2472,(R (R Z5859 u63 63) u127 127),Z2472,Z2472⟩,⟨Z3501,(R (R Z6718 u68 68) u83 83),Z3501,Z3501⟩⟩,⟨⟨Z775,Z4807,(R (R Z7470 u80 80) u99 99),Z775⟩,⟨(R u116 Z1861 116),Z5517,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6092,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3696,(R (R Z6803 u68 68) u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4014,(R (R Z6939 u80 80) u99 99),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R Z5225 u106 106),(R Z7799 u99 99),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R (R Z5642 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2959 121),(R Z6346 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4370,(R Z7120 u88 88),(R u71 Z331 71)⟩,⟨(R u92 Z1436 92),Z5332,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R Z2291 u106 106),(R (R (R Z5787 u63 63) u106 106) u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3339,(R Z6532 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z564,Z4651,(R Z7267 u75 75),Z564⟩,⟨(R u1 Z1672 1),Z5450,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R (R Z5962 u68 68) u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,(R Z6739 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z854 65),Z4830,(R Z7538 u82 82),(R u65 Z854 65)⟩,⟨(R u102 Z1951 102),(R Z5549 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2766,(R Z6142 u99 99),Z2766,Z2766⟩,⟨Z3762,(R Z6826 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4206,(R Z7009 u99 99),Z88⟩,⟨(R u57 Z1242 57),(R (R Z5257 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z5673,Z2194,Z2194⟩,⟨(R u121 Z3048 121),(R Z6384 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4458,(R Z7155 u99 99),Z387⟩,⟨Z1487,(R Z5373 u106 106),Z1487,Z1487⟩,⟨(R Z2344 u110 110),Z5812,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3386,Z6618,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z631 78),Z4714,(R Z7304 u80 80),(R u78 Z631 78)⟩,⟨(R u102 Z1750 102),Z5476,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6000 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3610,(R (R (R Z6757 u68 68) u75 75) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R Z938 u20 20),(R Z4862 u106 106),(R (R Z7605 u83 83) u99 99),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),Z5572,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,(R Z6200 u75 75),Z2828,Z2828⟩,⟨Z3818,(R (R Z6856 u68 68) u99 99),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4254,(R Z7052 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1296,(R (R Z5284 u63 63) u127 127),Z1296,Z1296⟩,⟨(R (R Z2240 u75 75) u99 99),Z5703,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R u126 Z3195 126),(R Z6430 u83 83),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z455,(R Z4562 u106 106),(R (R (R Z7189 u75 75) u80 80) u83 83),Z455⟩,⟨Z1554,(R (R Z5396 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2432,(R (R Z5836 u63 63) u127 127),Z2432,Z2432⟩,⟨Z3445,Z6662,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),Z4779,(R Z7430 u80 80),(R u7 Z707 7)⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R Z2637 u52 52),(R Z6046 u82 82),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3649,(R (R Z6785 u68 68) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z1067,Z4886,(R Z7653 u99 99),Z1067⟩,⟨(R Z2024 u99 99),Z5595,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2874,(R Z6244 u83 83),Z2874,Z2874⟩,⟨Z3859,(R Z6875 u68 68),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R (R Z6903 u75 75) u82 82),(R u65 Z21 65)⟩,⟨(R Z1127 u82 82),Z5208,(R Z7769 u99 99),(R Z1127 u82 82)⟩,⟨(R u102 Z2072 102),Z5629,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2946 57),(R Z6316 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4334,(R Z7095 u83 83),(R u71 Z318 71)⟩,⟨(R u92 Z1424 92),(R (R Z5311 u63 63) u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2260,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2260,Z2260⟩,⟨Z3320,(R Z6500 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z518,Z4627,(R (R Z7223 u75 75) u83 83),Z518⟩,⟨Z1606,(R Z5433 u106 106),Z1606,Z1606⟩,⟨Z2488,Z5863,Z2488,Z2488⟩,⟨Z3517,(R (R Z6724 u68 68) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R Z782 u14 14),Z4814,(R Z7480 u80 80),(R Z782 u14 14)⟩,⟨Z1888,Z5523,Z1888,Z1888⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6104 u75 75),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3713,(R (R Z6809 u68 68) u83 83),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R (R Z6946 u82 82) u83 83),(R u1 Z38 1)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5231,Z7812,(R (R Z1177 u83 83) u88 88)⟩,⟨(R u121 Z2125 121),(R (R Z5649 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),(R Z6356 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4391,(R Z7127 u88 88),(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5342 u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2295,Z5794,Z2295,Z2295⟩,⟨Z3353,Z6580,Z3353,Z3353⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4670 u63 63) u127 127),(R (R Z7272 u75 75) u99 99),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),(R Z5464 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R (R Z5972 u68 68) u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z6743 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z873,Z4834,(R Z7545 u82 82),Z873⟩,⟨(R u102 Z1957 102),Z5555,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2800 126),Z6152,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3778,(R (R Z6833 u68 68) u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4222,Z7031,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5271 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2206,(R (R Z5679 u63 63) u127 127),Z2206,Z2206⟩,⟨(R Z3069 u127 127),(R Z6398 u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4474 u106 106),Z7162,(R u1 Z398 1)⟩,⟨Z1498,(R Z5377 u106 106),Z1498,Z1498⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5821,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3413,(R Z6630 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z644,(R (R Z4726 u63 63) u127 127),(R (R (R Z7400 u80 80) u82 82) u88 88),Z644⟩,⟨Z1767,Z5481,Z1767,Z1767⟩,⟨(R u116 Z2589 116),(R Z6008 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3615,(R (R Z6761 u68 68) u75 75),Z3615,Z3615⟩⟩,⟨⟨Z1032,(R Z4866 u106 106),(R Z7611 u83 83),Z1032⟩,⟨(R u7 Z1990 7),Z5578,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2837,(R (R Z6208 u75 75) u99 99),Z2837,Z2837⟩,⟨Z3825,(R Z6860 u68 68),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4275 u106 106),(R (R Z7068 u80 80) u82 82),(R Z268 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5289,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2244,(R (R Z5707 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z6438 u83 83),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4574 u106 106),(R (R (R Z7195 u75 75) u80 80) u99 99),(R Z462 u14 14)⟩,⟨Z1559,Z5400,Z1559,Z1559⟩,⟨(R Z2448 u127 127),Z5841,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3470,Z6674,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4783 u63 63) u127 127),(R (R Z7440 u80 80) u88 88),(R u7 Z716 7)⟩,⟨Z1823,Z5499,Z1823,Z1823⟩,⟨(R u116 Z2695 116),Z6056,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3656,(R (R Z6789 u68 68) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z1074,Z4890,(R Z7669 u99 99),Z1074⟩,⟨Z2047,(R Z5610 u106 106),Z2047,Z2047⟩,⟨Z2878,Z6260,Z2878,Z2878⟩,⟨Z3863,(R Z6884 u75 75),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z6889,(R u1 Z7 1)⟩,⟨Z1082,(R (R Z4897 u63 63) u127 127),(R Z7707 u88 88),Z1082⟩,⟨(R Z2054 u38 38),(R Z5615 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z2905 116),Z6280,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4294,(R (R Z7075 u80 80) u99 99),(R u102 Z289 102)⟩,⟨Z1355,Z5294,Z1355,Z1355⟩,⟨Z2249,(R Z5757 u106 106),Z2249,Z2249⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6460,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4582 u106 106),(R (R Z7203 u75 75) u82 82),(R u78 Z478 78)⟩,⟨Z1580,Z5415,Z1580,Z1580⟩,⟨(R Z2453 u127 127),(R (R Z5849 u63 63) u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3488,Z6706,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),Z4795,(R Z7462 u80 80),(R u7 Z725 7)⟩,⟨Z1833,(R (R Z5507 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u116 Z2700 116),(R Z6074 u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3666,(R (R (R Z6795 u68 68) u82 82) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3986,(R Z6913 u75 75),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),Z5215,(R Z7779 u99 99),(R u7 Z1137 7)⟩,⟨Z2083,Z5635,Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z6328 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4347,(R Z7102 u83 83),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5320,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2275,(R (R (R Z5778 u63 63) u106 106) u127 127),Z2275,Z2275⟩,⟨Z3325,(R Z6512 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z550,Z4639,(R (R (R Z7241 u75 75) u88 88) u99 99),Z550⟩,⟨(R u92 Z1633 92),Z5439,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z5870 u63 63) u127 127),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3528,(R Z6730 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z817 1),Z4821,(R (R Z7497 u82 82) u83 83),(R u1 Z817 1)⟩,⟨(R u102 Z1900 102),(R Z5542 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6120 u83 83),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3733,(R (R Z6814 u68 68) u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R Z6967 u83 83),(R u1 Z43 1)⟩,⟨(R Z1203 u20 20),Z5239,Z7837,(R Z1203 u20 20)⟩,⟨(R u46 Z2143 46),(R Z5665 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3020 57),(R Z6370 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4417 u63 63) u127 127),Z7147,(R u7 Z340 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5347,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),(R (R Z5801 u63 63) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3373,Z6600,Z3373,Z3373⟩⟩,⟨⟨Z618,(R (R Z4691 u63 63) u127 127),(R Z7279 u75 75),Z618⟩,⟨Z1720,(R Z5469 u106 106),Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R Z5982 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R (R (R Z6749 u68 68) u75 75) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R Z885 u20 20),Z4841,(R Z7558 u82 82),(R Z885 u20 20)⟩,⟨(R u102 Z1969 102),(R (R Z5565 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6178 u75 75) u82 82),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3787,(R Z6848 u68 68),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4238,(R (R Z7042 u75 75) u88 88),(R Z164 u20 20)⟩,⟨(R u121 Z1274 121),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,Z5694,Z2213,Z2213⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6414 u83 83),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4502,(R (R Z7173 u75 75) u80 80),(R u65 Z422 65)⟩,⟨(R u126 Z1539 126),Z5382,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,Z5826,Z2423,Z2423⟩,⟨Z3425,(R Z6642 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z695 78),Z4769,(R (R (R Z7412 u80 80) u83 83) u88 88),(R u78 Z695 78)⟩,⟨Z1779,(R (R Z5487 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2629,(R Z6018 u68 68),Z2629,Z2629⟩,⟨Z3632,(R (R Z6772 u68 68) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z1051,Z4872,(R (R Z7617 u83 83) u99 99),Z1051⟩,⟨(R u7 Z1997 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2851 u63 63),(R Z6220 u75 75),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3830,(R (R Z6866 u68 68) u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3923,(R Z6894 u99 99),(R u1 Z14 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4902 u63 63) u127 127),(R (R Z7713 u88 88) u99 99),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2058 102),Z5620,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,(R (R Z6296 u80 80) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4311 u63 63) u127 127),(R Z7079 u80 80),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),Z5299,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,(R Z5762 u106 106),Z2253,Z2253⟩,⟨(R u126 Z3304 126),Z6474,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z497,Z4590,(R (R Z7210 u75 75) u82 82),Z497⟩,⟨Z1591,Z5422,Z1591,Z1591⟩,⟨Z2463,Z5853,Z2463,Z2463⟩,⟨Z3495,(R Z6715 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4804,(R Z7467 u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1843 u52 52),Z5514,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2704 116),Z6082,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3690,(R (R Z6800 u68 68) u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3999,(R (R Z6933 u80 80) u83 83),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z5219,Z7793,(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),Z5639,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z6336 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4362,Z7110,(R u71 Z328 71)⟩,⟨(R u92 Z1433 92),Z5327,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2287,(R Z5784 u106 106),Z2287,Z2287⟩,⟨Z3333,(R Z6522 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z557,(R (R Z4647 u63 63) u127 127),(R Z7261 u75 75),Z557⟩,⟨(R u1 Z1663 1),Z5447,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z5956 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R (R Z6734 u68 68) u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z825 1),Z4826,(R (R Z7518 u82 82) u88 88),(R u1 Z825 1)⟩,⟨Z1911,(R Z5546 u106 106),Z1911,Z1911⟩,⟨Z2755,Z6134,Z2755,Z2755⟩,⟨Z3756,(R Z6821 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R Z6989 u88 88),(R u65 Z68 65)⟩,⟨(R Z1208 u20 20),Z5249,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u46 Z2154 46),(R Z5670 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3033 57),(R Z6378 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4430 u106 106),(R Z7152 u99 99),(R u7 Z344 7)⟩,⟨Z1476,Z5354,Z1476,Z1476⟩,⟨Z2334,(R (R Z5806 u63 63) u127 127),Z2334,Z2334⟩,⟨Z3382,Z6612,Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4706 u63 63) u127 127),(R Z7289 u75 75),Z625⟩,⟨(R Z1735 u38 38),Z5473,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2560,(R Z5994 u68 68),Z2560,Z2560⟩,⟨Z3593,(R (R (R Z6753 u68 68) u75 75) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z928,(R (R Z4848 u63 63) u127 127),(R (R Z7584 u83 83) u88 88),Z928⟩,⟨(R (R u102 Z1975 102) u110 110),Z5569,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6188 u75 75),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3805,(R Z6852 u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,(R Z7048 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z5281,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2237 u75 75) u99 99),Z5699,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6424 u83 83) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z444,(R (R Z4511 u63 63) u127 127),(R Z7184 u75 75),Z444⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5393,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2428,Z5832,Z2428,Z2428⟩,⟨Z3437,Z6654,Z3437,Z3437⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4775,(R (R Z7419 u80 80) u83 83),(R (R u78 Z703 78) u110 110)⟩,⟨Z1789,Z5491,Z1789,Z1789⟩,⟨Z2633,(R Z6034 u75 75),Z2633,Z2633⟩,⟨Z3644,(R (R (R Z6780 u68 68) u80 80) u83 83),Z3644,Z3644⟩⟩,⟨⟨Z1060,Z4877,(R Z7629 u83 83),Z1060⟩,⟨(R u71 Z2018 71),Z5591,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,(R Z6232 u75 75),Z2864,Z2864⟩,⟨Z3837,(R Z6871 u68 68),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3947,Z6898,(R u1 Z18 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5199,(R Z7723 u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u102 Z2069 102),Z5625,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z2939 57),(R Z6304 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4329 u106 106),(R (R Z7088 u82 82) u99 99),(R u7 Z315 7)⟩,⟨(R (R Z1393 u75 75) u83 83),Z5308,(R (R Z1393 u75 75) u83 83),(R (R Z1393 u75 75) u83 83)⟩,⟨Z2257,(R Z5770 u106 106),Z2257,Z2257⟩,⟨Z3317,Z6484,Z3317,Z3317⟩⟩,⟨⟨Z512,Z4614,(R (R Z7219 u75 75) u83 83),Z512⟩,⟨(R Z1603 u127 127),Z5428,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2479 u64 64),Z5860,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3503,(R Z6719 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z777,Z4810,(R (R Z7471 u80 80) u99 99),Z777⟩,⟨(R (R Z1866 u68 68) u99 99),Z5518,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u116 Z2709 116),Z6098,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3703,(R (R Z6805 u68 68) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,Z4018,(R Z6940 u80 80),Z35⟩,⟨(R u71 Z1169 71),Z5226,(R Z7802 u99 99),(R u71 Z1169 71)⟩,⟨Z2105,Z5643,Z2105,Z2105⟩,⟨(R u121 Z2960 121),(R Z6348 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4374,(R (R Z7121 u88 88) u99 99),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5333,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2292 u106 106),(R (R (R Z5788 u63 63) u106 106) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3341,Z6572,Z3341,Z3341⟩⟩,⟨⟨(R Z569 u28 28),Z4654,(R Z7268 u75 75),(R Z569 u28 28)⟩,⟨(R u1 Z1674 1),Z5451,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),(R (R Z5964 u68 68) u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,(R Z6740 u68 68),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),Z4831,(R (R Z7539 u82 82) u99 99),(R u65 Z856 65)⟩,⟨(R u102 Z1953 102),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2767,(R Z6144 u99 99),Z2767,Z2767⟩,⟨Z3763,(R (R Z6830 u68 68) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4214 u106 106),Z7012,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5268 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z5674,Z2196,Z2196⟩,⟨(R u121 Z3058 121),(R Z6386 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R Z7157 u99 99),(R u1 Z389 1)⟩,⟨Z1495,(R Z5374 u106 106),Z1495,Z1495⟩,⟨(R Z2345 u110 110),(R (R Z5813 u63 63) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,Z6620,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4718 u63 63) u127 127),(R (R Z7313 u82 82) u99 99),(R u78 Z632 78)⟩,⟨(R u102 Z1751 102),Z5478,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6002 u68 68) u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,(R (R Z6758 u68 68) u75 75),Z3611,Z3611⟩⟩,⟨⟨(R Z940 u20 20),(R Z4863 u106 106),(R Z7607 u83 83),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),Z5573,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2829,(R Z6202 u75 75),Z2829,Z2829⟩,⟨Z3821,(R Z6857 u68 68),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4262,(R Z7061 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5285,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z5704 u63 63) u127 127),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R u126 Z3197 126),(R Z6432 u83 83),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z456,(R Z4566 u106 106),(R (R (R Z7191 u75 75) u80 80) u88 88),Z456⟩,⟨Z1555,Z5397,Z1555,Z1555⟩,⟨Z2434,(R (R Z5837 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3446,Z6664,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),Z4780,(R (R Z7436 u80 80) u88 88),(R u7 Z710 7)⟩,⟨Z1819,Z5495,Z1819,Z1819⟩,⟨(R u116 Z2640 116),(R Z6048 u82 82),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3651,(R (R (R Z6786 u68 68) u80 80) u99 99),Z3651,Z3651⟩⟩,⟨⟨Z1070,Z4887,Z7656,Z1070⟩,⟨Z2030,Z5596,Z2030,Z2030⟩,⟨(R Z2875 u127 127),Z6248,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z3860,(R Z6877 u68 68),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R (R Z6904 u75 75) u83 83),(R u65 Z22 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5210,Z7771,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2073,(R (R Z5631 u63 63) u127 127),Z2073,Z2073⟩,⟨(R u57 Z2947 57),(R Z6318 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4338,(R (R Z7096 u83 83) u88 88),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5312 u63 63) u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2261,(R Z5774 u106 106),Z2261,Z2261⟩,⟨Z3321,(R Z6502 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z519,Z4630,(R (R Z7224 u75 75) u83 83),Z519⟩,⟨Z1614,Z5434,Z1614,Z1614⟩,⟨Z2497,Z5866,Z2497,Z2497⟩,⟨Z3519,(R Z6725 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z783,(R Z4816 u106 106),(R Z7483 u80 80),Z783⟩,⟨(R Z1893 u38 38),Z5524,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2713 116),(R Z6110 u80 80),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3715,(R (R Z6810 u68 68) u83 83),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R Z6955 u82 82),(R u1 Z39 1)⟩,⟨Z1191,Z5232,Z7814,Z1191⟩,⟨(R u121 Z2126 121),(R (R Z5651 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),(R (R Z6358 u82 82) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4399,(R Z7138 u99 99),(R u7 Z336 7)⟩,⟨(R u92 Z1443 92),Z5343,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u46 Z2297 46),(R (R Z5795 u63 63) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3355,Z6582,Z3355,Z3355⟩⟩,⟨⟨(R u92 Z588 92),Z4679,(R (R Z7273 u75 75) u99 99),(R u92 Z588 92)⟩,⟨(R u65 Z1695 65),(R Z5465 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R (R Z5974 u68 68) u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z6744 u68 68),Z3566,Z3566⟩⟩,⟨⟨Z881,Z4835,(R (R Z7547 u82 82) u99 99),Z881⟩,⟨(R u102 Z1960 102),Z5556,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2803 126),Z6168,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3780,(R (R Z6834 u68 68) u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z156,Z4223,(R (R Z7038 u75 75) u80 80),Z156⟩,⟨(R u57 Z1254 57),(R Z5272 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨Z3071,(R Z6400 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z401 1),Z4478,Z7163,(R u1 Z401 1)⟩,⟨(R u126 Z1530 126),(R Z5378 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5822 u63 63) u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3415,(R Z6632 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z651,(R (R Z4727 u63 63) u127 127),(R (R Z7403 u80 80) u82 82),Z651⟩,⟨Z1768,Z5483,Z1768,Z1768⟩,⟨(R u116 Z2598 116),(R Z6010 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3616,(R (R Z6763 u68 68) u75 75),Z3616,Z3616⟩⟩,⟨⟨Z1038,(R (R (R Z4867 u63 63) u106 106) u127 127),(R (R Z7612 u83 83) u99 99),Z1038⟩,⟨(R u7 Z1992 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,(R Z6212 u75 75),Z2838,Z2838⟩,⟨Z3826,(R Z6862 u68 68),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4278,(R (R Z7069 u80 80) u83 83),(R (R Z269 u14 14) u38 38)⟩,⟨(R u92 Z1317 92),Z5290,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2245,(R Z5753 u106 106),Z2245,Z2245⟩,⟨(R u126 Z3203 126),(R Z6440 u83 83),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4575 u106 106),(R (R Z7197 u75 75) u80 80),(R Z465 u14 14)⟩,⟨Z1564,(R (R Z5402 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2449,(R (R Z5842 u63 63) u127 127),Z2449,Z2449⟩,⟨Z3471,Z6680,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),Z4784,(R (R Z7454 u80 80) u99 99),(R u7 Z719 7)⟩,⟨Z1825,Z5500,Z1825,Z1825⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6058 u88 88),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3658,(R (R Z6790 u68 68) u80 80),Z3658,Z3658⟩⟩,⟨⟨Z1075,Z4891,(R (R Z7698 u88 88) u99 99),Z1075⟩,⟨Z2048,(R Z5611 u106 106),Z2048,Z2048⟩,⟨Z2888,Z6264,Z2888,Z2888⟩,⟨Z3864,Z6885,Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36624 ok36624)
