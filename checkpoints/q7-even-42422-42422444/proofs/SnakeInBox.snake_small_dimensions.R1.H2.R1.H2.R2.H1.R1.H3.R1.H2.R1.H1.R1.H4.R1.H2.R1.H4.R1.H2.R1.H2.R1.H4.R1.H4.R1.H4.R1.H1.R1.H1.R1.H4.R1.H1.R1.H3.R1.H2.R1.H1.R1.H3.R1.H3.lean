import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s40115 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473779) (lf 8781397859094644441110) (lf 90117)) (node (lf 123705863954589) (lf 864776895194464284) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878448541828) (lf 123159530176596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016101) (lf 1130514567077117972) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 98965375500340) (lf 7969876242132420296752) (lf 42334217805837)) (node (lf 15503646887) (lf 8412535047308448284716) (lf 15503646887) (lf 15503646887)) (node (lf 16040845519) (lf 9371927879724791709760) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 1130531060825522212) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 1144046255204073483) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 167133284016172) (lf 12080463924) (lf 167133284016172) (lf 167133284016172)) (node (lf 16711885013) (lf 9150611993433217990732) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 5460866824533992112136) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 7822338305145354944536) (lf 50029725442067) (lf 50029725442067)) (node (lf 2039961) (lf 131953610063926) (lf 2039961) (lf 2039961)) (node (lf 123709958062240) (lf 1130485978969063432) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391797) (lf 7453178237092054122508) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3441023) (lf 7969714100451206758426) (lf 1335435)) (node (lf 8265006124671624741008) (lf 85769021095964) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7047028745) (lf 136354475212896) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 1103500666028621846) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 14227767307) (lf 8781695125257353756746) (lf 7527046286980775231620)) (node (lf 1908873) (lf 864785691287486508) (lf 1908873) (lf 1908873)) (node (lf 14295916739) (lf 1116998268758081600) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 1103478677137915946) (lf 2007221) (lf 2007221))) (node (node (lf 6641530511650192507012) (lf 94568200896536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 1026919677798449204) (lf 16174817457) (lf 16174817457)) (node (lf 9224362949183415074970) (lf 1035944469642133588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 6493929528659879837704) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 8855464059666025971736) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117047) (lf 8412634131997808754742) (lf 140200686117047) (lf 140200686117047)) (node (lf 1603338648727339044) (lf 1103492968507588616) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342667) (lf 8781695091172493295628) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 954848888546885639) (lf 7969903251635556663322) (lf 4630814725)) (node (lf 1351717) (lf 8412697168098940895260) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 139654620758136) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203907735727) (lf 1130525562596212762) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695919) (lf 17046683659) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 8265096202707324796972) (lf 3020251173) (lf 3020251173)) (node (lf 117112149942421) (lf 1144030862041055304) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 1130525564072607792) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 8855247886883911794712) (lf 12282175639) (lf 12282175639)) (node (lf 12148170917) (lf 8486457135990288580660) (lf 12148170917) (lf 12148170917)) (node (lf 12913153249393756454942) (lf 1144034160576118874) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 7969849198544423469064) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 98966515908636) (lf 2214846491) (lf 2214846491)) (node (lf 12953575601) (lf 1144014369366818870) (lf 12953575601) (lf 12953575601)) (node (lf 13208400242012188368994) (lf 1103469879031496716) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3277151) (lf 7231817312605183361044) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852209157) (lf 94565113888779) (lf 7969876235535350530084) (lf 40133852209157)) (node (lf 15369412773) (lf 9371981903129110954012) (lf 15369412773) (lf 15369412773)) (node (lf 1062962225558880396) (lf 8855355995265201438784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192074417) (lf 1130531060557086752) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 1008918476045942860) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 9372026947921477763116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827027) (lf 139646433312840) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 1130534361507938372) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929301) (lf 139648178307096) (lf 88520954929301) (lf 88520954929301)) (node (lf 16577388695) (lf 9150611980239078457396) (lf 16577388695) (lf 16577388695)) (node (lf 140202699612367) (lf 9372026978707803340900) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 6272559594774731063308) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 8412535038512355262492) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 15033172040) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 1103512759985618956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 7453367392674450538516) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286727) (lf 3408249) (lf 7969759134248457289750) (lf 286727)) (node (lf 106113677893785) (lf 8265006121918684200988) (lf 106113677893785) (lf 106113677893785)) (node (lf 1695939) (lf 136353669906516) (lf 1695939) (lf 1695939)) (node (lf 61030076604459) (lf 1130534358286712852) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136196747268) (lf 12214255627) (lf 7969876249829001691198) (lf 81000834017453136196747268)) (node (lf 1450151) (lf 105564659515436) (lf 1450151) (lf 1450151)) (node (lf 6510190665) (lf 8855446067257749012544) (lf 6510190665) (lf 6510190665)) (node (lf 2023635) (lf 1103478676869480486) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 85772107743256) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 864790089333997620) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554264) (lf 9371981929517390020684) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3350935) (lf 5682263782215928414216) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033136959498) (lf 8265096191712208519192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532509) (lf 7527136373262611120182) (lf 532509) (lf 532509)) (node (lf 7181475939) (lf 1130491476527284232) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7010483400919983849484) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 810731505138958360) (lf 7969741122048971030554) (lf 1597603)) (node (lf 2885984291) (lf 8043699236229295472668) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 131956697071716) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 1130531059885998102) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647175) (lf 15033524320) (lf 647175) (lf 647175)) (node (lf 10994736873683535806474) (lf 8855301941074556616748) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728659) (lf 954875276826345544) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 1103500667370799146) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230220957683957892) (lf 8264916047727113371672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 1116991671688036404) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 1080980466318524500) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 6125012661583527231496) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682651) (lf 1116976278525526040) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200551833759) (lf 9371927874227233570870) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474425509) (lf 1103503963624030216) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 6272568606372032331796) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 1035913685531148316) (lf 8560081971703559094304) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 8412724189696705167388) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5167996997) (lf 1008911876090298432) (lf 5167996997) (lf 5167996997)) (node (lf 1144046262788341934) (lf 1103472079396962336) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11879456909) (lf 981890277923356679) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 123152416637000) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307046488) (lf 1130511271360757822) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1253401) (lf 7084369463003828371480) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8412697181293080428596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321435) (lf 8855464099248444571744) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 7969876220142187741192) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 7822230220953321111580) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 116561118134336) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040927463) (lf 1103473177566429196) (lf 16040927463) (lf 16040927463)) (node (lf 3440993) (lf 6272613642368306118676) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188989885655097350) (lf 1116987274916986924) (lf 7231979452087373643814) (lf 1188989885655097350)) (node (lf 125905692565637) (lf 9150666010240467468316) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 8412670166292385923136) (lf 1695823) (lf 1695823)) (node (lf 132507124957360) (lf 1103475378200330276) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12013723795) (lf 1117004867103031372) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 8412535051706494795828) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 8486457149184428113996) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 1103509465611436106) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805780631) (lf 8412580072309605793816) (lf 10805780631) (lf 10805780631)) (node (lf 12953510069) (lf 9371981916323250487348) (lf 12953510069) (lf 12953510069)) (node (lf 1843297) (lf 1144040757645885542) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7453151215494289850380) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140627843104918) (lf 105563585773596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 16107044936) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 1103469879568367636) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162479) (lf 5903651740395191353366) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 7969849206241004863510) (lf 548883)) (node (lf 123708011454621) (lf 8855301932278463594524) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286981) (lf 126458467762266) (lf 5973286981) (lf 5973286981)) (node (lf 1630361895557480490) (lf 1130493676490096662) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293049477) (lf 1026920777309929483) (lf 8560262132181328658494) (lf 95118293049477)) (node (lf 1450149) (lf 119858310889516) (lf 1450149) (lf 1450149)) (node (lf 1513262256589733960) (lf 1026926275271098432) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 2056371) (lf 1130514568285077542) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 8264843990133075312664) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 8412580087702768582708) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224209946) (lf 9372026965513663807564) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 7453151213295266594824) (lf 3383707) (lf 3383707))) (node (node (lf 711654513434574986) (lf 8855392002071987912728) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 864791191127326774) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1130494775062216712) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 8560054939110678544396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 1008889888743620632) (lf 7969759136447480545306) (lf 1409359877)) (node (lf 12013838499) (lf 8855355975473992138780) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 131956831289446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 1130493676758532122) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302673) (lf 15436177510) (lf 1302673) (lf 1302673)) (node (lf 783720904639398026) (lf 1008900880974020652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972369477) (lf 1117004865827602504) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 1130531061228175402) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650327059) (lf 6715425574329711493144) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148170899) (lf 8265060178308352278580) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 8412724223781565628506) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 7453178234893030866952) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682637) (lf 6715389547731715719196) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019871287591070) (lf 8486529194683838267446) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9003074085041039229124) (lf 1103512759717183496) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473749) (lf 7969669061156398088212) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 8560172043696106668064) (lf 11074183301)) (node (lf 15369281699) (lf 8486529180390187106332) (lf 15369281699) (lf 15369281699)) (node (lf 1495237412451287052) (lf 1080969471201968192) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144045712428351662) (lf 1103478676466827296) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 792721505079361672) (lf 105562445267008) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318390243469) (lf 9371972904725949218860) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 1080989262411497544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 1130525565012131902) (lf 2089211) (lf 2089211))) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 9371927873127721943092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321423) (lf 1035953265735155812) (lf 15101321423) (lf 15101321423)) (node (lf 3326235) (lf 8560262102494514708488) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 8486313007608072929308) (lf 6375596055) (lf 6375596055)) (node (lf 11880144581317376901187) (lf 126456722931776) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 16040911075) (lf 1103478675124649996) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 7969714097152671875092) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 98960878764043) (lf 8560081977201117233194) (lf 221195)) (node (lf 1324087979878400006) (lf 810742495758942252) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 6375989323) (lf 9150539929242110165056) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1103486373316771876) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 125351439925259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 8265123241897275113548) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443547838) (lf 1130525566756962392) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10268876937) (lf 918817891968155672) (lf 10268876937) (lf 10268876937)) (node (lf 1499289) (lf 12214403126) (lf 1499289) (lf 1499289)) (node (lf 6510288929) (lf 1117024657037197418) (lf 6510288929) (lf 6510288929)) (node (lf 3260715) (lf 8781316788803793485836) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 119857237147676) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 119860458373196) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 1130494775867523092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 7453178242589612261398) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8781695096670051434518) (lf 1204357)) (node (lf 7084274890716363292816) (lf 954848888547246108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 48933166948361) (lf 139652607492186) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 1130500273559961622) (lf 15906676941) (lf 15906676941))) (node (node (lf 6346382602072256233604) (lf 1138760) (lf 8560262135479863541828) (lf 6346382602072256233604)) (node (lf 15637717129) (lf 11543593004) (lf 15637717129) (lf 15637717129)) (node (lf 1728595) (lf 1035933474525855808) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1103509463195516966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626117) (lf 8855139800492854706200) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766673) (lf 9371810779537410097204) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 9150593983432754987092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 5682272789415183171592) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 8412724187497681911832) (lf 1286173) (lf 1286173)) (node (lf 1432179870104207390) (lf 1026920777310076982) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1876069) (lf 1103486371437723656) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 8560145011103226118156) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 8560081968405024210970) (lf 2483134469)) (node (lf 15235080355) (lf 8486457122796149047324) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 16643981418) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735783) (lf 1130507970409906202) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433739) (lf 16107044875) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 1035944469373550664) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783927) (lf 1103492971191943216) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256632915856673923078) (lf 7822230218754297856024) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1035947768177016922) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 8560036922513145774088) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084556) (lf 7527046286976412385308) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592305) (lf 9371972910223507357750) (lf 4362592305) (lf 4362592305)) (node (lf 9003074085041038983332) (lf 1103464381473275916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440987) (lf 6125012668180596998164) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 94567328710700) (lf 8560081973902582349860) (lf 73735)) (node (lf 12148121765) (lf 9371972895929856196636) (lf 12148121765) (lf 12148121765)) (node (lf 121509793800333) (lf 8043699256020504772672) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 1103500666699710496) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 125353654517832) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 9371981911925203976236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827033) (lf 1080990361923141704) (lf 1827033) (lf 1827033)) (node (lf 2007277) (lf 1103500669115629636) (lf 2007277) (lf 2007277))) (node (node (lf 48929945329673) (lf 125354526933016) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388631) (lf 9150593965840568942644) (lf 12282388631) (lf 12282388631)) (node (lf 140202833862815) (lf 1080989262411546724) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178789) (lf 5682263784414951669772) (lf 3178789) (lf 3178789))) (node (node (lf 12819112095) (lf 100066027552796) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 139650862661696) (lf 15235326147) (lf 15235326147)) (node (lf 16577781927) (lf 1103500665357533196) (lf 16577781927) (lf 16577781927)) (node (lf 3359079) (lf 7969786154746709934100) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1269899) (lf 981883684142137396) (lf 8560262121186212380714) (lf 1269899)) (node (lf 12282290339) (lf 9150395803058917769260) (lf 12282290339) (lf 12282290339)) (node (lf 14966972619) (lf 8486484164185122619456) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 1103500666968145956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 1080990363735162982) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 8486511192379956658252) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 1130531064717836382) (lf 3187075) (lf 3187075))) (node (node (lf 14563942553) (lf 83569997840408) (lf 14563942553) (lf 14563942553)) (node (lf 1482905) (lf 123157516910646) (lf 1482905) (lf 1482905)) (node (lf 123709890961569) (lf 1130480481410842632) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 6125012663782550487052) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516225564) (lf 10469851164) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125907840311429) (lf 13691076684) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175145191) (lf 1130500273425743892) (lf 16175145191) (lf 16175145191)) (node (lf 3457393) (lf 6494001593950499291158) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 6494019608349008805910) (lf 155653)) (node (lf 123705863954585) (lf 7527136358968959959068) (lf 123705863954585) (lf 123705863954585)) (node (lf 1026937276495052932) (lf 125358553464916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081641) (lf 1103500665894404116) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887652997285959254020) (lf 1080962874132037643) (lf 8560262124484747264048) (lf 9887652997285959254020)) (node (lf 1035927981531652258) (lf 819749697295401004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302231113) (lf 8412724209487914467392) (lf 5302231113) (lf 5302231113)) (node (lf 2007219) (lf 1103512761596231716) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 6346382606463792283672) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369155863667154988) (lf 131953475846196) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14564368537) (lf 9371972922318135263308) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 5534653800828964536328) (lf 3285391) (lf 3285391))) (node (node (lf 10404098780955983101962) (lf 8412634115505134338072) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1116998272919437464) (lf 136351656640566) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123709823844512) (lf 1103466580228128776) (lf 123709823844512) (lf 123709823844512)) (node (lf 3473717) (lf 7969687071156861091852) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3473791) (lf 6494001596149522546714) (lf 1597579)) (node (lf 8265006124671490523280) (lf 1080949679992668188) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57730333745161) (lf 139653010145376) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929895) (lf 1130522263792844822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 14228217940) (lf 8781695132953935151192) (lf 253963)) (node (lf 1044931881714614408) (lf 7527136367765052981292) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295916691) (lf 1144019866924957760) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 1130500274902138922) (lf 8523817079) (lf 8523817079))) (node (node (lf 7822122132367603810436) (lf 7084324427007554584600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686353) (lf 1035926877187407924) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956382669815962) (lf 8855473099850629562452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 7453160220494521352200) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 9150611964845915668504) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 918834386655871030) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603336999258325028) (lf 1130514566271811592) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391821) (lf 5682272796012252938260) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 8781559990880253329434) (lf 9463472261)) (node (lf 55528894275619) (lf 8855419025868775440412) (lf 55528894275619) (lf 55528894275619)) (node (lf 981896882577490058) (lf 918839882200711232) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203773452495) (lf 1103509462390210586) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927837191354318986) (lf 17046790270) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 1035947767908483144) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264484952) (lf 1103509463866605616) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282159251) (lf 9150395792063801491480) (lf 12282159251) (lf 12282159251)) (node (lf 12148170901) (lf 8855392017465150701620) (lf 12148170901) (lf 12148170901)) (node (lf 105785658228184424664121374) (lf 9372026973210245202010) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 8560145008904202862600) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 7084360458003596869660) (lf 2214846487) (lf 2214846487)) (node (lf 12953575585) (lf 9372026953419035902006) (lf 12953575585) (lf 12953575585)) (node (lf 108203214782563847118798886) (lf 1130491476795719692) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293535) (lf 7453178241490100633620) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1188963496369373188) (lf 94567328989228) (lf 8560262117887677497380) (lf 1188963496369373188)) (node (lf 15369281669) (lf 1080949679992946716) (lf 15369281669) (lf 15369281669)) (node (lf 1062970472097464460) (lf 9150503900445091135552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990184) (lf 1130534359092019232) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013707411) (lf 1026932874555457612) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 100067638165556) (lf 11879702699) (lf 11879702699)) (node (lf 2023647) (lf 1117024657037197384) (lf 2023647) (lf 2023647)) (node (lf 69826438225983) (lf 1130522267282505802) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 864774696171208728) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 9371972909123995729972) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587343) (lf 9372063007504822370404) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 6493920523659648335884) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 8486322014807327686684) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 15301640264) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 1130534357749841932) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391851) (lf 7969876226739257507860) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 8781415873493153955862) (lf 155659)) (node (lf 123705863938201) (lf 8412580074508629049372) (lf 123705863938201) (lf 123705863938201)) (node (lf 1892547) (lf 139652204838996) (lf 1892547) (lf 1892547)) (node (lf 1630363545429098570) (lf 1130488178931875862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293082253) (lf 12214951990) (lf 8560172060188781084734) (lf 95118293082253)) (node (lf 15637815463) (lf 11543314476) (lf 15637815463) (lf 15637815463)) (node (lf 7583932489) (lf 9150593972437638709312) (lf 7583932489) (lf 7583932489)) (node (lf 2023603) (lf 1130500274633703462) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 7084252369413516525592) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 7527136372163099492404) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 1080976068272013388) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 5903624711100845686792) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 8412670144302153367576) (lf 87421711769747) (lf 87421711769747)) (node (lf 434221) (lf 7822284278442500816950) (lf 434221) (lf 434221)) (node (lf 7181492323) (lf 1103472077786349576) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 7453205258689818394636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 873787397950750852) (lf 10201686040) (lf 6494019610548032061466) (lf 873787397950750852)) (node (lf 2886000675) (lf 8412634117704157593628) (lf 2886000675) (lf 2886000675)) (node (lf 58829174300739) (lf 136354743648356) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856897103) (lf 1130534358420930582) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647199) (lf 15301640203) (lf 647199) (lf 647199)) (node (lf 1342130966025822218) (lf 9150449846254446313516) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 14698569923) (lf 981896874993221704) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 1130522265135022122) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309060) (lf 8855211858086892765208) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 1144013269854912564) (lf 3691421747) (lf 3691421747)) (node (lf 14832853149) (lf 1144030862041235540) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 6272586614173472079880) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 9150666008041444212760) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 8412724203990356328502) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497681061) (lf 1130525561388253192) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375445) (lf 6493929535256949604372) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 1080949681804935196) (lf 7969849211738563002400) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 8486511165991677591580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167996941) (lf 1026926274868215872) (lf 5167996941) (lf 5167996941)) (node (lf 1080995317645164718) (lf 1130493677161185312) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715081) (lf 1026926277485690944) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 9371954890327439704108) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 1080987063388209224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130793) (lf 1130514569895690302) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143619768341) (lf 819738699897421848) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 8486484157588052852788) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 9150612004428334268512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 8191237149027105013768) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 8043591149838238384156) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 119859653066816) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1130494775330652172) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 6493974571253223391252) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10268778629) (lf 12080021515) (lf 7969849215037097885734) (lf 10268778629)) (node (lf 125906229436549) (lf 9372026939125384740892) (lf 125906229436549) (lf 125906229436549)) (node (lf 647243) (lf 8486457142587358347328) (lf 647243) (lf 647243)) (node (lf 132506990739632) (lf 1130496975964553252) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 819754095341912116) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 954875278302806092) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773386943) (lf 1130531063375659082) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893321) (lf 864774698452910104) (lf 10268893321) (lf 10268893321)) (node (lf 1499317) (lf 9150666023434607001652) (lf 1499317) (lf 1499317)) (node (lf 6510338137) (lf 9150666050922397696102) (lf 6510338137) (lf 6510338137)) (node (lf 3162411) (lf 7969660049559096819724) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 10469572636) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 16643981384) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 1130491477332590612) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211631) (lf 6125012669280108625942) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 8560145016600784257046) (lf 548899)) (node (lf 123705863905425) (lf 9150449837458353291292) (lf 123705863905425) (lf 123705863905425)) (node (lf 7047028805) (lf 14630600794) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 1130494776001740822) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479093893) (lf 1144014369366392843) (lf 8781623061066245931070) (lf 112710479093893)) (node (lf 11879620745) (lf 123156845821996) (lf 11879620745) (lf 11879620745)) (node (lf 1513271052682756168) (lf 8855464081656258527296) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 1859795) (lf 1103500667102363686) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 8412417942723020161048) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460909) (lf 8486367063997741006900) (lf 12953460909) (lf 12953460909)) (node (lf 1558295504352788506) (lf 9371927890719907987540) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7969660047360073564168) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615114) (lf 9150539907251877609496) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823350956087) (lf 8855301946572114755638) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 1130496974085505032) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 8560081960708442816524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 774704907143184412) (lf 7231916395095520575514) (lf 2483101701)) (node (lf 15235063971) (lf 9150503880653881835548) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 136354877866086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143666995278) (lf 1130494776270176282) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1433745) (lf 868359) (lf 1433745) (lf 1433745)) (node (lf 95669055742090) (lf 1116987273641525292) (lf 95669055742090) (lf 95669055742090)) (node (lf 48933972369429) (lf 1144026463994478664) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040055) (lf 1130534359763107882) (lf 2040055) (lf 2040055))) (node (node (lf 84022336846697872777953286) (lf 98966247473176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 8412634130898297126964) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 8486511200076538052698) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 7969687068957837836296) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 94568469331996) (lf 121506572181645) (lf 121506572181645)) (node (lf 9371810785588483047582) (lf 1026920777712959542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9003074085041039229092) (lf 1130534357481406472) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490133) (lf 8191029990041315360788) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 8560262115688654241824) (lf 13221666949)) (node (lf 99517413499043) (lf 1026906484061798428) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871749) (lf 1116998268757803072) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 1130500274231050272) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1144019866924613643) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 1035922479409578028) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834291348) (lf 1117018059967332424) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 1103509464806129726) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233367) (lf 10201137176) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512780695877238806) (lf 8412724202890844700724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114603743) (lf 8855473108646722584676) (lf 17114603743) (lf 17114603743)) (node (lf 3178785) (lf 8560289124092278980616) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 8855247889082935050268) (lf 6375858207) (lf 6375858207)) (node (lf 1614019) (lf 12885770304) (lf 1614019) (lf 1614019)) (node (lf 15504007335) (lf 1130500272888872972) (lf 15504007335) (lf 15504007335)) (node (lf 3424613) (lf 8191075026037589147668) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 98965375221812) (lf 7231979454286396899370) (lf 352267)) (node (lf 1324114368157466630) (lf 7527082324569524437036) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7449731147) (lf 9371900858127027437632) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1130507971080994852) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1080989264223535204) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 12080185396) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 981896876067078220) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555359906676926) (lf 1103509466550960216) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14563877013) (lf 954846689523990552) (lf 14563877013) (lf 14563877013)) (node (lf 2039991) (lf 112162400469046) (lf 2039991) (lf 2039991)) (node (lf 1585320401457315872) (lf 1144050653250650218) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 6124994649384040972300) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 123155772080156) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 123158993305676) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282160193960349040712) (lf 1103475377126588436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309935) (lf 8781343815899115896854) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 6272613645666841002010) (lf 1335429)) (node (lf 8264866511433774596240) (lf 1008892084880998428) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 57729259970569) (lf 125359358771296) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 1130507970141470742) (lf 15906676909) (lf 15906676909))) (node (node (lf 7526974222789667537028) (lf 13690830855) (lf 8781623064364780814404) (lf 7526974222789667537028)) (node (lf 1450121) (lf 131952938975276) (lf 1450121) (lf 1450121)) (node (lf 6107603027) (lf 8855473088855513284672) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1130531060959739942) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670533) (lf 9150287705672744402968) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 918833285130944564) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675210) (lf 8855464092651374805076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 6051207670890045292552) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 9150593950447406153752) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432213955031851038) (lf 1035927976699035702) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 55531981545509) (lf 1130507969201946632) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227973) (lf 7969876222341210996748) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 864776894657298439) (lf 7969876230037792391194) (lf 4630618117)) (node (lf 12013887651) (lf 8855392004271011168284) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 17046683754) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192058063) (lf 1130511268944838682) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695883) (lf 16107266160) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 116555346772040) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023655) (lf 1130514568956166192) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856606773254) (lf 8264952076524132401176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187621) (lf 9371864822732938641460) (lf 3557187621) (lf 3557187621)) (node (lf 69825498701915) (lf 8855473103149164445786) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 8560054936911655288840) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 8855211860285916020764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592289) (lf 1035927976967716918) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 6272586620770541846548) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 981879282806915079) (lf 7231979450987862016036) (lf 188423)) (node (lf 11611185285) (lf 1035913683316555804) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161841) (lf 1103503965234642976) (lf 7584161841) (lf 7584161841))) (node (node (lf 3422773267) (lf 126453166161992) (lf 3422773267) (lf 3422773267)) (node (lf 1062946280693907620) (lf 1080958476085968940) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14967054487) (lf 1117019159478976584) (lf 14967054487) (lf 14967054487)) (node (lf 2007261) (lf 1103503967650562116) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233353) (lf 10201415704) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292327) (lf 9371954894725486215220) (lf 12819292327) (lf 12819292327)) (node (lf 14967070927) (lf 1117018059967381604) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 5903624713299868942348) (lf 3195173) (lf 3195173))) (node (node (lf 14966595743) (lf 7084369465202851627036) (lf 14966595743) (lf 14966595743)) (node (lf 1663171) (lf 13690830920) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 1130525561656688652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408231) (lf 7231979442191768993812) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1400971) (lf 1008905281906409524) (lf 7231979457584931782704) (lf 1400971)) (node (lf 15503515811) (lf 9371756731943835041836) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 981890278997311552) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 1103503965503078436) (lf 2023669) (lf 2023669))) (node (node (lf 29138736029701) (lf 131948912394247) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446957) (lf 123157382692916) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 9150593979034708475980) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 1130534363252768862) (lf 3195139) (lf 3195139))) (node (node (lf 14563877001) (lf 1080947480969412632) (lf 14563877001) (lf 14563877001)) (node (lf 2039989) (lf 125356540198966) (lf 2039989) (lf 2039989)) (node (lf 123709958095064) (lf 1103463281693196296) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260721) (lf 6272586616372495335436) (lf 3260721) (lf 3260721))) (node (node (lf 10625756967207516225560) (lf 131951865233436) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 125908377182341) (lf 131955086458956) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 1103486372243030036) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 7231871356900223533078) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 7231889371298733047830) (lf 286725)) (node (lf 123708011454623) (lf 7822284264148849655836) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 14227947604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117024664621465828) (lf 1103509461987557396) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887797112474035109892) (lf 1080962875944468532) (lf 8781623053369664536624) (lf 9887797112474035109892)) (node (lf 1368229) (lf 9150404810258172526636) (lf 1368229) (lf 1368229)) (node (lf 6510207049) (lf 8486511185782886891584) (lf 6510207049) (lf 6510207049)) (node (lf 2056439) (lf 1130534359360454692) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190675) (lf 6641530511643681980440) (lf 99516071190675) (lf 99516071190675)) (node (lf 167133284139057) (lf 136351522422836) (lf 167133284139057) (lf 167133284139057)) (node (lf 16711950553) (lf 1035940071595622476) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 5682227753418909384712) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 918817893981454360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532533) (lf 139650191573046) (lf 532533) (lf 532533)) (node (lf 1859683) (lf 1130488177992351752) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 8781343810401557757964) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3506559) (lf 7231871359099246788634) (lf 1335443)) (node (lf 1335331) (lf 1116978477548503068) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 1130525562327777302) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647179) (lf 14630469643) (lf 8781695136252470034526) (lf 647179)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 9150666030031676768320) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 1130507971483648042) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957885309074) (lf 774702703623634968) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607889) (lf 98963160629300) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305051) (lf 9150621005030519259220) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 8559964864919107715080) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 9371972893730832941080) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117023) (lf 954863183674900534) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603338648727093284) (lf 1103500665089097736) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178833) (lf 6051207677487115059220) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 954848892238331932) (lf 8781623041275036631066) (lf 10000343173)) (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 954868679756546112) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452463) (lf 1130531060154433562) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 105562444988480) (lf 9731940489) (lf 9731940489)) (node (lf 3288703013) (lf 9150539918246993887276) (lf 3288703013) (lf 3288703013)) (node (lf 121510599237781) (lf 1144034160575987784) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161192) (lf 1130531061630828592) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282224791) (lf 9371756720948718764056) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 9150539922645040398388) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357932668928030) (lf 8486529217773582450784) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3490073) (lf 8781505937789120135176) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 810733699665920028) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 12885491776) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238713586335782) (lf 1103472078054785036) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3318163) (lf 7969687075554907602964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143286557491204) (lf 1080958476085461003) (lf 8781623046772594769956) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 1116978477548781596) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854107422429315212) (lf 9371864829330008408128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 1103473179177041956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 1035940071326973959) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 7084369478396991160372) (lf 11879702695) (lf 11879702695)) (node (lf 1826967) (lf 1144046255204073544) (lf 1826967) (lf 1826967)) (node (lf 1720444884563640414) (lf 1103503968053215306) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10268893333) (lf 7822284261949826400280) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 8855473082258443518004) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587295) (lf 1080990361923174502) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 7010429357724455305228) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 819740901202378780) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 15435874376) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 1130485979774369812) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 8560172037099036901396) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 7453277321781414592534) (lf 286731)) (node (lf 106113677893777) (lf 8486367050803601473564) (lf 106113677893777) (lf 106113677893777)) (node (lf 1892559) (lf 123159932829786) (lf 1892559) (lf 1892559)) (node (lf 1630363545429098538) (lf 1130491477466808342) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479126669) (lf 864791188308672523) (lf 8781532989073698357310) (lf 112710479126669)) (node (lf 1368201) (lf 112161729380396) (lf 1368201) (lf 1368201)) (node (lf 7584096333) (lf 9371954901322555981888) (lf 7584096333) (lf 7584096333)) (node (lf 2056419) (lf 1130507971215212582) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 702645109585575960) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 7822284277342989189172) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 1144026463994724428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 6493920521460625080328) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 8486457120597125791768) (lf 120407194837147) (lf 120407194837147)) (node (lf 434205) (lf 8412580088802280210486) (lf 434205) (lf 434205)) (node (lf 15504023779) (lf 1130493675550572552) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7969714092754625363980) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 83572212432920) (lf 7231889373497756303386) (lf 1089541)) (node (lf 11208532131) (lf 8486421093999130017820) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 139653278580836) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 1103469879971020826) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1216014782356865030) (lf 15301959780) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 1342130965958639626) (lf 9371810775139363586092) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14698569875) (lf 1008918473160097864) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 1130525563669954602) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 7822338320538517733428) (lf 12282405043) (lf 12282405043)) (node (lf 15101305045) (lf 9150666041026793046100) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 6493947543058389352456) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 9372062965723380514840) (lf 121506572230797) (lf 121506572230797)) (node (lf 1144019871287656622) (lf 1008906379203444790) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 128108474179749) (lf 1103509461182251016) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 7231799298206673846292) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 8560145022098342395936) (lf 11074117765)) (node (lf 11611185315) (lf 1008892085552283676) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1035933474257174592) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788145326) (lf 1130494776672829472) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 11879456905) (lf 1035933476740448320) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 8855464070661142249516) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1117015860944044104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712016089) (lf 1103500668712976446) (lf 16712016089) (lf 16712016089))) (node (node (lf 13745439023113) (lf 7822239225953552613400) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 8855419039062914973748) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 9371972933313251541088) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 8560172030501967134728) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 8264952078723155656732) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 123158187999296) (lf 5033730115) (lf 5033730115)) (node (lf 16577798375) (lf 1103475376589717516) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 83572548509828) (lf 12080734260) (lf 8560145025396877279270) (lf 83572548509828)) (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 778319) (lf 954868681233039424) (lf 778319) (lf 778319)) (node (lf 974947) (lf 1103478676735262756) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1144034160575987719) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 9150404814656219037748) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 8855392030659290234956) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678942) (lf 1130534361910591562) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88520954912905) (lf 9150449835259330035736) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581239) (lf 9372026952319524274228) (lf 1581239) (lf 1581239)) (node (lf 53332690018337) (lf 9372026979807314968678) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 8191020978444014092300) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732825) (lf 112160655638556) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 17046683720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 1103472078591655956) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244399) (lf 6272586621870053474326) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8560172038198548529174) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 9371810766343270563868) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899512329) (lf 131956025983066) (lf 4899512329) (lf 4899512329)) (node (lf 16175177933) (lf 1130496975025029142) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835717) (lf 12885426187) (lf 8781695118660283990078) (lf 112711552835717)) (node (lf 1351817) (lf 125355869110316) (lf 1351817) (lf 1351817)) (node (lf 1513271053890732108) (lf 9150611986836148224064) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 1859763) (lf 1130522264866586662) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 8486204919017992585240) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 8855301945472603127860) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287405265141786) (lf 8412724220483030745172) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 8191020976244990836744) (lf 3211529) (lf 3211529))) (node (node (lf 981870491076804746) (lf 9371900836136794882072) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956063) (lf 918834384642572342) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 1103478674856214536) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 7231979437793722482700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 810733704162213916) (lf 7453277323980437848090) (lf 4630585349)) (node (lf 11476983971) (lf 8265096193911231774748) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 139653412798566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584177088541573198) (lf 1130496975293464602) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1695889) (lf 868363) (lf 1695889) (lf 1695889)) (node (lf 94569476931722) (lf 1144008871808401452) (lf 94569476931722) (lf 94569476931722)) (node (lf 46734814781461) (lf 1008922871206674504) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 1130507971886301232) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256524826167014998022) (lf 7084360455804573614104) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388627) (lf 8486421107193269551156) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 8855464095949909688410) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 8559982879317617229832) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 7084324429206577840156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019320927797406) (lf 8855464076158700388406) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9003056068993060733092) (lf 1103463281961631756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359067) (lf 8781325800401094754324) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 864785695783780396) (lf 8781695102167609573408) (lf 13221798021)) (node (lf 125905692565667) (lf 8855464061865049227292) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1144019866924679232) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211049) (lf 1130507970812559392) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 112159514787912) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 8855473077860397006892) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967054547) (lf 1144039658134208584) (lf 14967054547) (lf 14967054547)) (node (lf 2056429) (lf 1130531062570352702) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292339) (lf 8486511179185817124916) (lf 12819292339) (lf 12819292339)) (node (lf 15101321375) (lf 9150621013826612281444) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 8781695088973470040072) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 9150395794262824747036) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 131954281152576) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 1130507969470382092) (lf 16577847527) (lf 16577847527)) (node (lf 3457381) (lf 7969732111551181389844) (lf 3457381) (lf 3457381)))) (node (node (node (lf 614411) (lf 918833289358835764) (lf 8560145027595900534826) (lf 614411)) (node (lf 1324114369164140550) (lf 8412526040109193527340) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7449862223) (lf 8265123235300205346880) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103489671851704356) (lf 811059) (lf 811059))) (node (node (lf 29138736029715) (lf 1117018061242564708) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 112162266251316) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 9371927886321861476428) (lf 66526426865689) (lf 66526426865689)) (node (lf 9408965512754617893054) (lf 1130531064315183192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805780617) (lf 1008889885857742872) (lf 10805780617) (lf 10805780617)) (node (lf 1581237) (lf 116560447045686) (lf 1581237) (lf 1581237)) (node (lf 123710025212065) (lf 9372063014101892137072) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178801) (lf 6272568601973985820684) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796184) (lf 125354795368476) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125908377247941) (lf 125358016593996) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404901) (lf 1130496974890811412) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342703) (lf 6125057705276382412822) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 7010483408616565243930) (lf 1597573)) (node (lf 8265006124671624773784) (lf 1026906483658915868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7047159881) (lf 15033253984) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 1103489670912180246) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 13690830859) (lf 8560289157077627813956) (lf 7527046280383705464964)) (node (lf 1908913) (lf 136350985551916) (lf 1908913) (lf 1908913)) (node (lf 1745107) (lf 9371981922920320254016) (lf 1745107) (lf 1745107)) (node (lf 2007269) (lf 1103512761730449446) (lf 2007269) (lf 2007269))) (node (node (lf 117110136348821) (lf 9371648634557661675544) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 954862082686779444) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675162) (lf 9150611997831264501844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 6124994647185017716744) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 9371954879332323426328) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719620923899934) (lf 1080963973643829302) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 57731139018789) (lf 1103489669972656136) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 8560172032700990390284) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 864776899690758172) (lf 8560172040397571784730) (lf 2483200005)) (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 136355548954736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058031) (lf 1130514567479771162) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433759) (lf 16643981323) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 918828889097732140) (lf 3288703019) (lf 3288703019)) (node (lf 1531270608053633044) (lf 1080980466318344264) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 1103500667773452336) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 8412526029114077249560) (lf 10268893331) (lf 10268893331)) (node (lf 3557072917) (lf 8265096207105371308084) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701855) (lf 9371981937213971415130) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 8560081958509419560968) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489035404) (lf 9150359765465805717532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356162593) (lf 9371981917422762115126) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 1103466580496564236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 6493947549655459119124) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 7969849213937586257956) (lf 319495)) (node (lf 15369347237) (lf 8855473069064303984668) (lf 15369347237) (lf 15369347237)) (node (lf 1062970472097464516) (lf 8412634137495366893632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662138928) (lf 1130525562998865952) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5570256915) (lf 131950724382792) (lf 5570256915) (lf 5570256915)) (node (lf 1062946280693907596) (lf 1144008871808679980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 2023641) (lf 1144040757645852744) (lf 2023641) (lf 2023641)) (node (lf 1941725) (lf 1103509465208782916) (lf 1941725) (lf 1941725))) (node (node (lf 10330573015638421454868) (lf 131951596797976) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819292311) (lf 8486529193584326639668) (lf 12819292311) (lf 12819292311)) (node (lf 17114587355) (lf 1144039658134257764) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 6051198665889813790732) (lf 3227941) (lf 3227941))) (node (node (lf 10671579287) (lf 819740898920677404) (lf 10671579287) (lf 10671579287)) (node (lf 1728707) (lf 14227767368) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1103509461450686476) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 7969849205141493235732) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1663115) (lf 1026919680415924276) (lf 7969849220534656024624) (lf 1663115)) (node (lf 12282355879) (lf 100067101294636) (lf 12282355879) (lf 12282355879)) (node (lf 1827023) (lf 8855419045659984740416) (lf 1827023) (lf 1827023)) (node (lf 2056437) (lf 1130525563267301412) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 136348770959466) (lf 46732801155093) (lf 46732801155093)) (node (lf 167130062790700) (lf 125356405981236) (lf 167130062790700) (lf 167130062790700)) (node (lf 66526426767385) (lf 8486529206778466173004) (lf 66526426767385) (lf 66526426767385)) (node (lf 3219847) (lf 1103512766159634536) (lf 3219847) (lf 3219847))) (node (node (lf 7969714099905612644488) (lf 1116976278525247512) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581209) (lf 126456051843126) (lf 1581209) (lf 1581209)) (node (lf 1013431976714764448) (lf 1130484879457419272) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309873) (lf 6493947545257412608012) (lf 3309873) (lf 3309873))) (node (node (lf 88521357631641) (lf 136349911810076) (lf 88521357631641) (lf 88521357631641)) (node (lf 1026937276964839618) (lf 136353133035596) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136905372803301) (lf 1130507970007253012) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359091) (lf 7453232285785140805654) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 7453250300183650320406) (lf 548869)) (node (lf 88521223381137) (lf 8043645193033766928412) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026937276964839556) (lf 131955623329876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076801067) (lf 1130531059751780372) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9887797121270128132100) (lf 1116991672963498036) (lf 8781695110963702595632) (lf 9887797121270128132100)) (node (lf 15637733541) (lf 9371765739143089799212) (lf 15637733541) (lf 15637733541)) (node (lf 7583948873) (lf 1008911876761583680) (lf 7583948873) (lf 7583948873)) (node (lf 2023651) (lf 1130496976098770982) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 6715317487938654404632) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 139650057355316) (lf 11879702701) (lf 11879702701)) (node (lf 15101272217) (lf 8855473095452583051340) (lf 15101272217) (lf 15101272217)) (node (lf 3318163) (lf 5534689829625983565832) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033204142090) (lf 8855355973274968883224) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 532525) (lf 864791188845625398) (lf 532525) (lf 532525)) (node (lf 6913040483) (lf 1103469878763061256) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 6272613637970259607564) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 702645114081869848) (lf 7453232287984164061210) (lf 1597587)) (node (lf 2617548835) (lf 7822338307344378200092) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 15301689444) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 1103509462121775126) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253959) (lf 14630871130) (lf 253959) (lf 253959)) (node (lf 1342096881098178570) (lf 8412580083304722071596) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1728707) (lf 9372026958916594040896) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 1130514568553513002) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230218758660702340) (lf 7822194189957278826520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320592) (lf 1080962874132201524) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853205) (lf 9371981933915436531796) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 8781325793804024987656) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 8855473066865280729112) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833775) (lf 981884781439172662) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474425541) (lf 1130522262853320712) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 6124994653782087483412) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 1008892087766876188) (lf 8781695098869074690074) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 9371927859933582409756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 981890277923422272) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341966) (lf 1130534358689366042) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10805715085) (lf 954868683447631936) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 9371900847131911159852) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1026943867054456904) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 1130534360165761072) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 819742003801809042) (lf 100065759117336) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12148056213) (lf 9371900851529957670964) (lf 12148056213) (lf 12148056213)) (node (lf 12913288357382577569822) (lf 1026943867457142880) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522841) (lf 7453367386077380771848) (lf 3522841) (lf 3522841))) (node (node (lf 6375612447) (lf 7527082315773431414812) (lf 6375612447) (lf 6375612447)) (node (lf 12953460897) (lf 112163071557696) (lf 12953460897) (lf 12953460897)) (node (lf 15638257891) (lf 1130493675819008012) (lf 15638257891) (lf 15638257891)) (node (lf 3342687) (lf 8781343814799604269076) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1188989884648439812) (lf 1080958477897957420) (lf 8781695104366632828964) (lf 1188989884648439812)) (node (lf 125906229502117) (lf 1144000075715657756) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097415308) (lf 8265096213702441074752) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990128) (lf 1130494776941264932) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403111059) (lf 1080976070084001868) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 819754093060210740) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621060246) (lf 8265096220299510841420) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1720444884563640382) (lf 1130525565817438282) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954929289) (lf 8265006119719660945432) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 9150620987438333214772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161129118) (lf 1117019159479009382) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 7231790286609372577804) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 8855256896282189807644) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 868424) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243913) (lf 1130488178797658132) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457387) (lf 8560199058696801173524) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 7231979443291280621590) (lf 286739)) (node (lf 123705863938193) (lf 864776897476165660) (lf 123705863938193) (lf 123705863938193)) (node (lf 15436726466) (lf 125358956118106) (lf 15436726466) (lf 15436726466)) (node (lf 1630363545428901930) (lf 1103472078725873686) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552868493) (lf 918834388870463542) (lf 8560199081786545356862) (lf 112711552868493)) (node (lf 1908903) (lf 116559775957036) (lf 1908903) (lf 1908903)) (node (lf 7584096329) (lf 8486529200181396406336) (lf 7584096329) (lf 7584096329)) (node (lf 2056403) (lf 1103489671985922086) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 7822122132363240767512) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 8265006135112823734324) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275530) (lf 9150666036628746534988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 7010429355525432049672) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 954846691000483864) (lf 120407060603027) (lf 120407060603027)) (node (lf 368669) (lf 8486367065097252634678) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 1103473177297993736) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 8560027917512914272268) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 954846693215076376) (lf 7453250302382673575962) (lf 872488965)) (node (lf 11476967587) (lf 918820093004709916) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 15435907174) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 1130491477735243802) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 15435874315) (lf 1187979) (lf 1187979)) (node (lf 783720904639398026) (lf 954857684640268332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 1080976068271767624) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 1103509463463952426) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238650343447) (lf 9371720692151699734552) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 8043699249423435006004) (lf 12148170915) (lf 12148170915)) (node (lf 15101305037) (lf 9372026969911710318676) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7231817306008113594376) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 6641602571436743295004) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287656606) (lf 9371954895824997842998) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 130307497435301) (lf 1130531058946473992) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 7453160227091591118868) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 810742500255236140) (lf 7969876233336327274528) (lf 13221601413)) (node (lf 12148056227) (lf 9150593952646429409308) (lf 12148056227) (lf 12148056227)) (node (lf 5167947789) (lf 105560230395968) (lf 5167947789) (lf 5167947789)) (node (lf 9372026984762097385646) (lf 1130496975696117792) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879587985) (lf 105560230330379) (lf 11879587985) (lf 11879587985)) (node (lf 130303739125925) (lf 9150611975841031946284) (lf 130303739125925) (lf 130303739125925)) (node (lf 9002984002601856041108) (lf 1035953265466703944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 1130522266477199422) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 48929945346069) (lf 8264961083723387158552) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 9150566944242804670516) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195679) (lf 9150666047623862812768) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 8560199052099731406856) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 8412526031313100505116) (lf 4228112407) (lf 4228112407)) (node (lf 5570650179) (lf 125357211287616) (lf 5570650179) (lf 5570650179)) (node (lf 15638257831) (lf 1130496974353940492) (lf 15638257831) (lf 15638257831)) (node (lf 3375461) (lf 7453205263087864905748) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 864790093830291508) (lf 8560262118987189125158) (lf 106507)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 909391) (lf 8855392024062220468288) (lf 909391) (lf 909391)) (node (lf 974931) (lf 1130500274499485732) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1026943869671735392) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 9371765743541136310324) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 9150539935839179931724) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555360443678910) (lf 1103503968992739416) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805780629) (lf 9371810764144247308312) (lf 10805780629) (lf 10805780629)) (node (lf 12953510041) (lf 105565330604086) (lf 12953510041) (lf 12953510041)) (node (lf 6510338081) (lf 9372063008604333998182) (lf 6510338081) (lf 6510338081)) (node (lf 3244331) (lf 8559955859918876213260) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777241) (lf 116558702215196) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 116561923440716) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738633) (lf 1130493676355878932) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260783) (lf 6493947550754970746902) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7969903249436533407766) (lf 1138821)) (node (lf 123708011454609) (lf 918820090991411228) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745221) (lf 136354072559706) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177901) (lf 1103478675795738646) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552966797) (lf 12886040640) (lf 8560199085085080240196) (lf 112711552966797)) (node (lf 1908901) (lf 126455380754476) (lf 1908901) (lf 1908901)) (node (lf 1513271053890732104) (lf 9371972915721065496640) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 1728691) (lf 1130525563401519142) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 702645111867277336) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 9150449850652492824628) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066907) (lf 1008922871877861460) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8781316786604770230280) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 9371927857734559154200) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672799) (lf 954863182198407222) (lf 69823216672799) (lf 69823216672799)) (node (lf 1035953273856082082) (lf 1130500272620437512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457347) (lf 7969849200743446724620) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 7969786158045244817434) (lf 1409392645)) (node (lf 12013854883) (lf 8412670146501176623132) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 16107044970) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584177088541540430) (lf 1130500273828397082) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302667) (lf 1138794) (lf 1302667) (lf 1302667)) (node (lf 95668988559498) (lf 7822338316140471222316) (lf 95668988559498) (lf 95668988559498)) (node (lf 48933972254741) (lf 1026937269984591944) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089207) (lf 1103489672657010736) (lf 2089207) (lf 2089207))) (node (node (lf 10256632912558071889926) (lf 810731500642664472) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 819754100241744018) (lf 8855355988668131672116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832738461) (lf 9371972930014716657754) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 8781343808202534502408) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084564) (lf 774704902646890524) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 9150611981338590085174) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 1130484879725854732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391835) (lf 5903651739295679725588) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 94562832187403) (lf 8560054952304818077732) (lf 7231862348606289805445)) (node (lf 125906229436579) (lf 9150611967044938924060) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871693) (lf 7822338327135587500096) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 1130514567882424352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 123154631229512) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 9150620983040286703660) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777875) (lf 126450951569480) (lf 1777875) (lf 1777875)) (node (lf 2056413) (lf 1130534361105285182) (lf 2056413) (lf 2056413))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388647) (lf 8855446060660679245876) (lf 12282388647) (lf 12282388647)) (node (lf 140202833862863) (lf 9371981942711529554020) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 5534689831825006821388) (lf 3277089) (lf 3277089))) (node (node (lf 10805829783) (lf 9371756723147742019612) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 136352327729216) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 1130514566540247052) (lf 16040911015) (lf 16040911015)) (node (lf 3506533) (lf 7969741118750436147220) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155211) (lf 954862086377865268) (lf 7453367404769078444074) (lf 1155211)) (node (lf 10847144912192639614982) (lf 8855247897879028072492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695947) (lf 8412697187890150195264) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 1130514568150859812) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 126450951569415) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 8412724216084984234060) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 1130534362850115672) (lf 3162371) (lf 3162371))) (node (node (lf 119307817394313) (lf 1026904284635660312) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953493657) (lf 119858981978166) (lf 12953493657) (lf 12953493657)) (node (lf 123710025179297) (lf 1103458883646619656) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 6493929530858903093260) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884652056) (lf 126454307012636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 117111747289221) (lf 126457528238156) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257893) (lf 1103478675661520916) (lf 15638257893) (lf 15638257893)) (node (lf 3408241) (lf 7453223278585886048278) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 7453205266386399789082) (lf 1204363)) (node (lf 8265006124671624773776) (lf 1035913683047874588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973286921) (lf 131956428636256) (lf 5973286921) (lf 5973286921)) (node (lf 1080994217999302828) (lf 1130514567211335702) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046286980976582794) (lf 13691347020) (lf 8781695121958818873412) (lf 7527046286980976582794)) (node (lf 15637815433) (lf 139649520484396) (lf 15637815433) (lf 15637815433)) (node (lf 14698586323) (lf 1080969471202246720) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 1130534359494672422) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283269) (lf 6641602569237720039448) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 1008905279020531764) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029609626) (lf 9371972926716181774420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 6272568599774962565128) (lf 3178765) (lf 3178765))) (node (node (lf 2214830107) (lf 8486529178191163850776) (lf 2214830107) (lf 2214830107)) (node (lf 1432213954964668446) (lf 1144014369366540342) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1603338648727339076) (lf 1130511267736879112) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 8560262104693537964044) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 85771235688476) (lf 8781532969282489057306) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 9371900838335818137628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 139654083887216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203907735759) (lf 1130522264061280282) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695903) (lf 16644137080) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 9371864818334892130348) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 1117009263874179144) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023607) (lf 1130522265537675312) (lf 2023607) (lf 2023607))) (node (node (lf 10671562903) (lf 8486313005409049673752) (lf 10671562903) (lf 10671562903)) (node (lf 1387137825643986964) (lf 8412670159695316156468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451407) (lf 1080983764853407834) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 7231979435594699227144) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 6715425576528734748700) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 1080963973644107830) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808365607) (lf 1130488178260787212) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162463) (lf 7010456383720266088468) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122313) (lf 1035922481624170540) (lf 8560145024297365651492) (lf 1122313)) (node (lf 12148056197) (lf 9150620974244193681436) (lf 12148056197) (lf 12148056197)) (node (lf 990904631520952460) (lf 918839884214009920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107185) (lf 1103509462792863776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659219) (lf 981896878281670732) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 9150666019036560490540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777815) (lf 131948912394312) (lf 1777815) (lf 1777815)) (node (lf 137455329968348) (lf 1103512763743715396) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10330573015638421438472) (lf 136349643374616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12282290327) (lf 8855464075059188760628) (lf 12282290327) (lf 12282290327)) (node (lf 14967070879) (lf 9150666049822886068324) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 1859779) (lf 14630469704) (lf 1859779) (lf 1859779)) (node (lf 62129454243941) (lf 1130531059214909452) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342697) (lf 8560145015501272629268) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1155085) (lf 1035926877187244039) (lf 8560145030894435418160) (lf 1155085)) (node (lf 15503581351) (lf 7084369473998944649260) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 9150566950839874437184) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 1103509463061299236) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 1117024657037197319) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369155863667154988) (lf 126455917625396) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101272277) (lf 8855464088253328293964) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 1130534363923857512) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 1143997876692123672) (lf 1269787) (lf 1269787)) (node (lf 2040001) (lf 12214681654) (lf 2040001) (lf 2040001)) (node (lf 123709958095008) (lf 1103464381204840456) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326257) (lf 7010456379322219577356) (lf 3326257) (lf 3326257))) (node (node (lf 106113677910173) (lf 139648446742556) (lf 106113677910173) (lf 106113677910173)) (node (lf 954875284410613892) (lf 139651667968076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175145189) (lf 1103489670777962516) (lf 16175145189) (lf 16175145189)) (node (lf 3391859) (lf 7969741119849947774998) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p40115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9c03782b90da61b4416482b71d0a00940148039231e391c0ce80830e3e1be43a491a7076202fc0f381e3088a3bec7158eed01b214340c251a7814e0f048d2c6d505ba0b8403d82ed2341467e05386d50da202bc05880b307620c648cf82dd23470b848d0c22f056d467e05380b10da202cc1d883191d8e0edc05a80af05721b4c04780c7018a11047318db31dda458c02c8075229d46763a588170e59466e0ec86d105ce0f141d851998df21d4c0fb51978da645ce03c8192a29345240ce80771bc5029e8b48eb30da245cc2438e63014e3b1c1e083ad06960d741ad8e2b1d3e016c1158291053609c47428db30ebe00cc0a891878df21c4c03144878da207641e183b0814f45a475980a705763a1415f8de3009a01dc8b986d31cc6458c14a8db3090e066404c80b12282064c1a5835d06b6391c7158e9f01b208ac8c3448780b2458c039848703ce078c0ef8efb1c56391c8a28151232b03648c9c0ad0e5e464637f873f0269121e03986d1076a0ec41ae835b076e38ac74f8151090d463e0ef9138a2e7029c8b48eb300e61b4405980b9017a0bc41738e9f1d8e0aec15f8e851bc6013404c819922e60eb41db83c31cc6462c8c6c2951b65462e243814902ae05447048e2b0ef7037c0a34487a2c601740fa87530eaa1d5c37c86ff0e061cac38b877b015a01a42438304a2e702cc05c91691d66029c1738ec705763a1415f8de3009a02641788e9f04560d2c1ae8e2b052a36cc8c48e63034e06bc8b9518980ba09c43af86f90e26458c8c381510006018a8c3c05d02a204cc8c0c27122fb1d043f88764a2e7391c06c81c900ba382414a8db3029a00c48b5c13300c6453639d885d902a1c4a42dc8170e6d029e368916b10b645f41d6835d22d6216c8be80a722d245cc759485b8da6217442d80a70162079c0f181df03b23bec7158e4701b245348a1517d876e45a475986d322d6216c053807322fa0b9c8a78ec6a2ff0f0c7315173a2f238aa8b5d16922d63aca8b4c07b22d145ae8b583b722fe45cc053807323021b448c2c35d0769460e0b3806ca3030bc41738e9f1d8e01748a7516ba2d645fe8b980a70da238ac8bf83b105da3acc8bcd1792277034c06c913aa2ff38ac02d80a7076e45fc17382ed1d8e3acc039914ea2ff45cc8bec6d122f543c603e90f0a2f70db41da517980b61b441d683b106960bc409d8e9f22ef1d0c115827122eb1c1c3b351738da6079c0ef8efb1c8e45c62869142a2df207c3f1c8190fc545b63b380ad0e0e1cca8b5c6d106ba0eb28adc6d322b545a617682b2814f458c73180a71c8e072471591678da20d748b2c3c30759029e8b18e63037e028c3698079032606940cc81a71c12378c01b80830e421bf43bb91631cc606fc36880a707620edc1e282fd1d8d458e0df86d30382070c7238e2b22bf01e48ad515d845609c2053c1bf014e1b4c36880b901820bc417382ed22ba3a7c7638eb31df608ac2b3915f075a0d2c13887650e061d048b18e47032e034c07380e11c5638240e181371cc6053c2bb8ef6a2c707248b0c35d1c55457e05183b705fa1dd437c876b054d457636981d1039a38ac723915b81ce065a8acc3b7229d455e17e9155815a454e3ba9151902a1caa8a7c6d305fa1dd437c872b015a11ac8a1514d9c8e398c8a4914500e214340c2874b0dfa452e39680aca29306640cd819d1c12378c8a3c04b0131451636984712287442c77651418da21fe605880b307691c2e38587f8a27f1a8c37390b10d8544f634686850502176a89dce4722731b4c89bc079032d44d6273847d219142d635190b4a2671a3c34283af881e11f427343ad875e02f41d651318da20bd432880bf07611e2e190866a8e1f18e437742398e1e1e2a11bc23704721a6288ac537222944be25d870d8f661b1c38688108e231c4440d512d811a119a895c6a50bd21b0a894c6a30dd1449e404878190321e02388c711100e1b1a892c6a30d8d448e119802a8f5f1ebc25d51218d561ba23c3c81d0f0d447e34f849d0a0614d408884cc8f5f20343d7511d81de03b434c47458e1a1d1288dc7ab0f6b20743da51198422160a192c3c906230c9418880c2a22f00940138596a22b083404681b8855f0bb4157511385d60ac23e4c80b101a1f22888c019004e0ffa887c4e509c203c21a2c34501c60482886c3db21a1442e03e847707b61112884c0df0241441e18091058ebe20543ba51038da21b7a880c6bb081d05b6065816d00d943fe3f88740a1fb11dc87dc40f21f3171c2e68698a1ef02ec0154233846208cc34c50f58d7611dc20750f380fa36ac878c479088943be35986cea1db1b340bc8508a1d7032c0eb8167043143a6331866b05d2439e24080c2a1cb14bc23150e38d0e1a4c27350e188d6125286fc0cb02ee01b286ec16f068e04aa3dfc8150f7d088e2978466843b088c058821ca1b7187436f50d9817a087a86bc6d1187543560678326a1a720543d250d180fa11dc21e50cf9b4614346d550cd8d4209842dc50cb8aea1b7a864c3d3081d431e35384fb0d8d431630e868f0d02430e29b86dea1830bbc15950bf846a0aba85ec6c50b4242ee40487d190321f4285cc68f0d02187485bc52f0dbd42d636290b38dce42c640390af903a206a856c6a70d8d42ae5ea838913f542a625084a30055429e11a82eb050533ee245848f19f5) (q (ReplayFast.packedGroup 6 0x23ec69f91f3a276143471951f180e61394369910b22f238f47488ee700ba44ec23a81cd22d947be39588150e3d47b61638300a3d701dc021809894c3189453051e78da230d43128c2ea3cb1b5c8f1806d02ce058c0db51e38dae010c02281ba95ab2b643128ad48e1302b43848734a3571cbc056516583c61b441769184a2b7089415b513b845609ca381c70300ee029c8b180a91d1601748ad80bd037e078c0ef81d91c6e01c4056872f0dfe1d8c89d8ec50b7a09cc112822b056e3a8a8adc70300ee02a474580a723ce46ac75191af0182478c8ad9164a3c708ac8b1805d0da645e471b91e304e616ec88591e51d7602b4304872d0dfa1e7c2728ec10a1a10d48f4c3cb081d478e8bc8e3722c601743b186ff0e5e478c05651ab8da20bb48d551e780e201cc71b8ea322720bb48e0c025056d45968b1805d0da202b439786ff0ec647041a59165076a0bb4751822b04e616f4762913b852e0a8489d51c180ba09c48ae82251d460bb415b51658da20d2c8b2515b80ee456c8e091b51ca51c0e053916301523a2c02e86d30da246946e9916900de3a8c38183ad23d2479c05683b5017203048ad8e5323ca38648e081d1232e3b041088566a2b707040e18e3722b638628f4c22b00de0174369872d0e5e1bf437f876d0ec609cc2de8ec522163aec30482a905860a5c737470381521c0c05351e780de06fc05651638da611cc8858eba82db01140b647039d1646948b48ea3045601741a582710eca1c0c3a087630dfe1cbc6e9806f08de02b40df916323cb45e471b91e3839a1394760517980f2456a8b1c1bf06963a2c02e86d11c3247041b8836d0386074489c83b11ca63b0406980e1016637e411081370aee053c75f40a98da20bc405481bf23552b6e3688ad523c62b6a054c0a722c645e417884870151478e3178ae0815301cc8d2916905e21b44142835b051a0eb41da83b703ce078c054913b0012370c6dd8dc7234e35e289dce531cde365c8d38e18801301cc15f800881531b4c0548473221644ea8b1d179234a45a417880a70da20d6c8b183b4a3c31cfc09951df81a603648c78e34a3bb442c71e51db80c6000c0994303860602b28ecc08305fa475e39091d5902e1dda8bcc28522f1474e8e680aca393472405651d1900a1cfa8e7c6d1194e327c3178c9aa39b1cfc8e5c8050e5d472639890ff02650c0e39983030e0f1c1c3be51c78392073471240098da60bf48ab87750012016c37c8e150ed6442c15486091c3d471603880731c6945e617886d122f2470e1ad83b4a38338dc0e48e18a37f38d40e48e14a37b01dc0d79146a377205439d517985e201dc8c680a7037e079c0f181df03b2458c03991791c2238c47258e7d08ea46540a8828d1b1946e603b8199033602640258deea2f3029c1788077231a458c03981d903c6079c0df91791ca638647608475234e0a346cb519580b646528d3c05b006605448cfc06322a302b48a88712a2f3029c1788077231a458c114807303c6079c0df86d30da20aec1ad83ad076e0bf43ba910b0df21dac15486091c3e016c89d516383be078c0f381bf1d4638d470a8ead00e2016c23a80ad0e561be43ba86d106b60eb41db828f060a195c758513b80e63aec73b8ee7057611d48ab40a78daa029c8d380772276458c178917905b6463611a82b6a2f3458c36883c122b1458e89d8e851d3e089c02e80a705721b543689179037e458c731919b1d8e0b6c17683b50762462e1a583b72365462688282fca2f33a7c36891791d8e0b9c8d480a7234e0b2c759807300ba1b440f38efb228a02b439786ff0ec645741a5917f87820eb28bcd13b1d0a3a7c11391a700ee029c15c86d505f20b6c17682b7004a463c723807122c20bb48d38077233e11a48a280c303ce3bea8b0c05d0da202b48ab872f076e1bfc1d68763069609c289dd1a7014e0ae436882cd05a23acc7638073227606fc0f381e31df638ac8a2805b015a1cbc37f876322c23a7c8ab9167a2ba0edc1a583aca2c344ec0df91a7014e0b34759807305a23b1c0f38efb228a078c715805b015a1cac37c877505720bf436883b722b30d6c1d6513ba34e029c1688ec7059a3acc03982b90da244ec0cc91971c8e456417883b507620d941db8e2b00b607248a75159a27606648cb8e47234e029c1668eb322b2398c1e191671c5607248bc5159a34e029c1688ec7052a36cc1668eb31d3e017403982b90da2458c8c491590759217642e875ea27745840a491a72316398c8da8e47231a0d2c14a8db300b2029c1668eb322fe1be439d875f22ba3a7c1b28e2b227646de0e48132a2ff45840a482951b6601648c58e630e26018c018816f1c1145868c6834b234e029c14a8db300b2462c73182cd1d66467c368917f0762086417881af1d3e38248ae80310ebe1be43898063029a45828bfd18b22fd46d60d39196a31b462c73186d122c9462e8c691a7014e0b3475991af05e23a7c1688ec700e61b448c483ad076e462a8c4d1a7014e0b34759822b069646248b051b385fa441413851b1902a1d7a8d7c6d123570ed41b683b0a34f469c05b91aea34f378c05391a52336398c03786d5234e0b7c8d781e703c6077c77d8e2b1c8e46c40a891aaa363016c8a29163232946be05391a5235b0b9c36891a8a3570a4c6d951a987820ec28d3cde3014e46948cd8e6322c6) (ReplayFast.packedGroup 6 0x38d415d8e31050a0a5c7198e4504560ab43b7876d100a205c3b1877722ba44ec1c985bb0b7a0c1472386530c9148fe15c9169247246bc71a9213090e461491f895b1c5e493e70581511b0946be91c81df235d493614282891ce60aec75a524b9d9611cc76b524580f24912924c22f0569491e0ef83b4a48b0ad41598025017a44e2921c22505693a0612285eb1d01490615283c7236a48146e982c31cdd48fe14d82951c6e0aec718517983ba45e291dc0790da648ea91ec0790da600bc0188dd51bfa48ee07081ab032948e617a82e70df146f606391bca25305440a68deb236a36da40dc81d103644a239bc737102e1c5291bce350c1238f2867d0cf1b0948d636886d5090219ac326523382ce48c6023806ca45f0be436886d50df20bd48d7922d817e48ae328864d245317e4335522788e248028c2c6d103c64612912c0c523d5488e070918ea28f02c405b91469bdf37bc0a58e10a43f078c90f522185f21be290fc35d028d48469088e0b03823832903c8150ed5481690292071b9d4876369921ba2163a9a8b0c07b05da0acc15b82b9044a458290cc3b70609485e4028762a42b38546fa8d93241305340995205858e0afc7354d398eaa2b76402871695b71b4c8858da29203017490247ed82a207d2381c6d308e6480237fc05b24291be605486d315ba480456e80a70e0602a436a868d0d0a1be414b86650bb6480c3f68eea8df32b7438180a9014e1b5434686850df219942ed86ff1d021fb632b85bd18611bfe15192130da6442c77592090cae2b6c8d286fd818a34e237cc6fd15ba1fb405387030da60a848858e1f1cee368c11380332412017436a86d10cce11bc32c83010eea1de437c86ff0e561d7c38b827304e2018c317812f120202b2904c2b9057645a475346fd95ba1fb436986fd23bf442c70f5167857647d237ec0a90e062b748b391df0da20eb41a580a70da6016c88580730daa1a343428e91045645743b086fd0eda0aa415d8e77052e19942ed92091dd5477e05386d124063a9c748807b05da0acc15b83b1057208940df81e703be3b9c71e847500e245828b3cadd0fda1b4c368916723be387c70a807d242d477e8b38add0e0602a4053920323bd485e17682b7005211141b6920b817e0ed2901c6d32215477e3688ea71d2201ec17682b3056e121c15c8025044a395c8c7836d038638f41da807103ce458423a8ee6a2cf2b7438180a9014e1b54369868d0d0a459c33285db23be48248858eeaa3bf1b4c900516795ba02a436992010e060a5c0398add0da6459c15d91bfa21639da56ec0a715ba1824905920308e601d438180a9237e06fc0e181c922ce0aec15f91df0786485c14b8e31236a371a90bc6d50d1a1a1433285db239e0bec6b285bd1bbe46d472251cf8da232648e786291945477e8ef82971c95459e115805d0da20aa43b5876d0df21bf43ba876122ce0bf2909c6d106fa0dc41d651df8daa1a3434286650bb6482473051bf84560af48b04adda416480c02e80a708e601d4909916915ba393c0e180ad0e5e1bfc3b191bf1b260a8414a8eb11cd616f41138272a37f01740e180ad0e5e1bfc3b1872b0df21c4c8d381511cd6018c14b80051d6216f41394add814e1c0c3f6807508e6480c905921315ba45a48ef805d01521b54368868d0d0a076424383c301660eb41a58371043246fc8da81a51b9e37d41638e6b052e0a5433285db1d62364c32b85bd029a269a8dfc075237e4856056872f0dfe1cfc09d4adda2d248540e191bf15ba393a90ac05d22c2455411386571cd60a5c7584adda2d2077c89c80e11bea465c0cc805d0da20f0c8da83ad1b9e0d2c01b80830e3e1c8437c86fd0ebe1ddc13a83010c4618a456e5213a416480c02e80a708e601d43f687030daa0ae48d2921305b60a5c758865722aa06fc0e191bf236a393a909d1a500ee0ae49059203014e11cc03a870305da0adc2438025044a463c8b0921183860724717520ba406029c23980750fda1c0c054920b1c2a01ec17682b3056e121c15c8025044a38348c78e0b03824582905c0750daa1b4415286090456482c14b8e1105b60aec8fa82a915ba18a4907c76d241b4754180520b8daa1a3434286650bb638a4904c6570b7a3592903c2bb1b8d48160188062a407029c05487030fda480c74386090daa481414b82db1cce0aec54c52058daa199474d8657186d480e709805b08e601d403d82ed05660adc15c8025049a463c7338e330392121c72691a71b22455415086571d3548068858e90a3ff205c3905155a2aa0c023f6c7ed014e1c0c36a86d10cce196461b862f187d47f61a5915ca3f7137c2bd42ff870a0bfa8fbc4e51bb5459602680988fdb078c8bc80a70e0602a4369910b09ca1fb48b28e871d5a38d4753847500ea01742728ead0da207348fb80ad22ae1cbc1db86ff075a1d8c1a58274a3ef078c2728ead0a1a073403a805d23ee02b28fcd1e523d547de15c807500ba1b44396872f0dfa1bfc3a5879f0ec609d4139834b001e004c8a083b5030a10c405c8199088e020404f8dcea3eb01cc02e822b227647ce15491f18ec2472e40b876c8fdb029c054870303c61fb269cc04300d91fb632c87ec91ef472c3b147ed89ca45e48f884730c1218cc3f686ff0ec623dc74b88fb80ba44ea47bc6d50da623ec33285f911ee47cc69c48fb8da6))) (q (ReplayFast.packedGroup 6 0x477c0df8059017a4a3c8cf5187a30e1caa948d17903c238948ef81d51c1a06fc02c80bd251e02b439588150e2648ec6f2803102ae018a947c07300de385493c8dbaa3bf1b4c23891dea51707540ef8059069a48f472a815100c61c4c40a872b0e764a2a946c19903294a2e0ef81d51caa05440df8059251637f406a8134a517077c0f08ed1037e016491d8dd500de4942944ceb5069a3862943cbc117a51dce3e28772a50b39bc75191a180f64682941c35d11654a0675584db1d5949fe1748650859308bc164479b900a1e6a93ec22f05b949ee06f921ea4f301dc16582b2a4ef19843265275a3de02b28cec0ad233a060a869c0ad092e434c395527385d2198a938c0d701aa38cc8bc8e12a2b31b448ac526f80f646ba164c07b05920ad291fc14d247d49b669c81f4a4d70164041806524d32b74391526781b204ca932c6d103be0b9c1d8526380e60a9a930c3851601497e8bf80aca4bb05640aa8de4a4b71b5417082df05c60ada92cc38517a5495e399925188da02b2920c059038607d40999129a3a21d523b8c7f10ee1064e03c86d303261b5c89c80e1037a01fc8bc91291bca48fe0ab8e0c8e531ea43c88728a3e71dcc3e2872685a301dc06482d122c91c2638487a8a35f08d417582b68e0b1f143825185a2f21b4405f81e10c9a38943718e2aa2ff1fc4398512f893613d48974e818f9215ca459c6d122fd218e35186c48f6f20643db480b901a202a3d6c73301591dae71c91791c35110e40c87ac84fb1b4c36888b31d0246bc431844322f209f475a8e1b00b61dac72a81c3230a02f405f81e11da247cc75282b7005208bc2228e731d9601d42389155234e194c6cd864d05423b5c32b8ed4a3e71b448f98ed70ca216ec8fa85d71d1947ce23a9240a30b45e413e8e1b0ed639540e1805b1d6a218c36b86d3032e064c012802701c206f48c28ea523e648fc76b924108d211cc2228ecaa48301cc05691550e5a195c40b8ed50eda0a3c154822b1d1948fe23f920d8da21b5491551f39d6a3a9403988630da61b4406084451d9647cc1798e8d23ea08ac2dd82a90c8e1db4329920ca3e73ad475280731dae0bdc2399155231b195c1478ed4a30b45e470d81c300b61b4c92282b7059a025c06082ef1ce6110476b8ecb00ea11cc8aa91a70cae366c86bc2a11da91dae431827d1d6a1b4c0ea8197032646d401280e1033237546fe806f006e020c390871f102e20543bb876b21ae0adc17783010cb23b5a86bcdd500de3a94154822b04523a341428e72919f0adc752427da2f2218c369868d0d0a1b4436a827d15322f4c1e4837f03aa065c0c991b5004a084416e82e1056e0a1414b825d01820bbc2ed85670da6435c6098c39183a309c617853b0bc23be213ec8630d221a1436a8a9917820d9c13e9240888746bc71c88cf08862f0691f90d6888722cc7408e37088638d48e28bc11c6608ac15492510ed5110e74091850885233e2218e8111660d2c13e8e33119e46161778e471c6e1b543338ba78cb230da467c05d1c6a471411591f322b9110e8d78e391d0222cc8c28e330886233c1e4836d174d4616431918d17831b548c28a98919f22cc740886304de110c1b6837f06fa233a431c6d500f601dc16e8862974f1b4c36881d703b608147058e41069a2f045d3853b1759494640a877505f9233e74091af1c7222cc36a8a9916fe30e41a68e0b028e009415b8e3505b647d414b825d1c8a178461344439c66017474091af1c7222cc36986d524a2233c71790d718262a6445b88b517a60e4c5bf92530ece1d8c1b583710f8a2014580895b0e0a1dbc1558e35056e00a4112822f05c2031c10c81af012e379c2218bf901f603d471e84270029494e02e915d04e2456c71a48cfa35e494c719805d1d0238dc71c88b30da61b440e283bd119e31ec65191570a7e13947205251a35e494c92881d71c5d494e7198e390d221a147058367069a2dfa928ce811c6e46bc71c924f877a2f4a8d7ce81235e48bc71b52498ec609c2920d18d230b0a1416d4e8191662a6418b8313060e30dc5e98e81230a45e461b90d70cfa1a4434686850da21b541448291053a0d9c2d98b7f184e0e4c76a85df185e176c909c47f0c99461686b867d0d1a1b5471c839316fe0a4414e83731c8a16cc61c85eb184d3a0636883b103be466c717923924260a6c8c2924f12b522ce74088b2a47f0e4c5bf4e818cfa1a3436a8291053a16cc613838717a60dfc1ba832118722c047408c369167435c33e86910d1a1a1436a923f249245e44598eb524822f4c1c98b7f06ce0dac142828f160239bc2d98245184d490615c92451d4645e470c8eb506da0f245bf81d524820d341428e8a916722cc5e9837507162c02459d17921ae1a4434286d505f630dc459839316fe0d9c147866a91670ae49229179116a22cc70d8ea5249a0aec15f8e8d1ce63754115829524760ab46cd8dfd0ede48f40a688050e2e018a924ce37247e38e445b90d705721b4c3689251016602f406092491c620aec1638e351b7e0ad4177801b1c8e02643718e410ace494c61b82fb17a6495610883c8a4a71b543335249a47e38e471b9251116e0ae414292491c66030471c8e37116a22cc86b86d11c6a0bdc11582ad0ede1db440288170ec61ddc8ae913b072616ec18286530c8d494645a88b71166435c15c86d10566) (q (ReplayFast.packedGroup 6 0x18ac72681db1d2e489c05e826f1c6601c40df80bf016e016436986d11bce3a7c32686531cce3a1c15b82b300520ae42228e910a1a3b2418d83031d153b263698bca9ccf18ac72681db1d2e09bc71986d31cce1c945e54e67817a18ac72680bf0da2379c74f864d0ca6076c74b922703fe399c1e38e8a9ccf09bc7198071037e02c405b805906060ae415f82bb1b9645947334de78c5639340ed8e97017a121c746826f1c661b4c36886e318321c9628692008c573b2439292a9247e3b2431581e71d2e09bc7198151037e0164933873b102a1d4c2b781fa8e4b3b2405f80bd0da21b5491586f88c57054402c862b0eaa201438b873f00c605440df8059000604d2315c72503ce05440df805903f607d40cc8de70e761d0440a87f10e261dd4398876500c600b40008005005e18ac2b78ec08c5706fc05f80b1017a02dc36882fd060a02b413982b90ca618ac04c864d1bc5379e0df815103ea06640fd92b503ce09bc02c92b31c6239042b68e3f026a034c06a8de700a20d1c0b98120a56b1c940a8826f017a02dc02c92710e261c5c40a88050e761de49598e3705fa0ae415d82b31c694ace0df80d902691c9639292a9869622ca938c05924e13b260df8ec923c23b24137923f02a206fc02c8e331d1a499c39f88050f1a0e62764c26f247e3b24719819f25514abe56e8778a55309bc7198151037e0164945528d833a4a2e06c807125193b261378151037e01641a68e3901b23b248c8c199232207d2764c26f069a38e4038812d037e02c405b8059253e4abc016802f006600d46ea8e731d92026404d82d1057211549448ecb08d6455a91fc15104de06fc05880b700b21b441db923f06960eb4945834d1c7201c4954929f255e00b401780351baa3b2404d84551d9611ac958d15100d14abe1378e3901b205440df805900ca1c4c40a873b0269233e05e80b7044a08ac467529f83d604b413781e9083e4a7a954c26f0da20d2c1d6834d1c7203640a881bf00b2066495481f7232346443aa52a983d609bc368834b075a0d3409681e90ae24a7e26c8ecea5230164034528b876e1b4491f834b075a054413781bf00b238cc746807101b20e4c4b0928b03324a360c191910e994a2e1378e3303d61b5c36889ff033607c46f88c2302e6160a91fc151025a09bc0df80590e4a38cc03892670e821fc4398923f015949c60198062a30b00bc8c2523f8da61a4434292271d2e079c1b38e8d252a2f042169200a3c305448b55185833a020a8a5ceb305923a12392c151037e45aa137c1bf017e02f405b86d303be07840ea826f2516452c8c28e8d1d2e393495392a91d0e491415b82b9004a00a40ca844503323a4403a91e1077a3a2c94892790fe2372c3928082a3c3054495381f524821d5c93887f11be21c9491d80831b9546169379185243611b48f0521b8da601cc03a921aa3c349bc8a5928b03aa06fc02c923f1c9e0544056872f251a201400191e0a51b4a2c0ea926f1c9e05448c3523fa51607548bc81bf016e016436992af247e05449468deb005e038405681950e56066440a871f01060afc94f52afa2964a2c0df8059255e000c8e452af837e4ab602c919ea30f01648c3528d9b8648ec6f55185a4de452c94581d503c2077c0df80591da239747568073230a02b4395872f102a20143a9873f251a0ef41448ec0a30b07843699184a2974a2c13781d503c206fc369914b1d2e39749378ead00e60a1473e91a7230b46148dfd10b1dcd461605f80bd0da211cc8c28efaa29709bc0ea81df037e02fc05e80b700b21b4c8df8e8d1c9a489c95392a91d0e491415b82b9004a00a40ca844503323a4403a914b102e1c840418dcb24f23a2c955c3bd22ad4aa613792a7244e4a2c0ea8e4d02a206fc02c8073233d4a9e01780311b9648ec6f852278da6489a8dfc46d237d4a7e1448e52a51f0ef418251bfa51e4a7c14286d3237d4a7e947926f253e4872952c6d32547442c765529f80e64a3c94581d5037e1b4c8d39292a51f49bc945817f04fa07540df8075251e18247278285234e39aa947c34b251e4a7c2eb92a1850a3a1294fc0bf017a1b441418651045a3a12947c075251607540df80bf017a1b448c291a71cc54a2e137817f04fa45e4709926f1c2a480c70f86091c5602fc05e92578da246162eb8650a2b715bc24b488d817e02f436885cb0ca109be0f09179037e02f402c928b24ae38948ef826f251e02b439788050ec602f405b915d04e2456c70a426fa2f2077c92b8e1b03aa383494586910d0a09bc1b38059079238641de888d2309495e94581d503c245e40df805922d648fc0a88deb1cba48ec6e1806f253a1d9c3e29256a53b02f405b915d04e2476e8ad8e4ea2d701648ed87c50ece09c4007800522d54a6e8ad8eaca3b7016438d874323b54a6623a914491ef23dc13a52979cc2198473152958da62dda949d10b1cad4a463a081bf00b2054409c528d837e02dc02c86d302a204cc0fa80d325194a2e94581d503be45e402c8e0d1c364a441e49289077a22548c2d17903aa38340ef8e1b077a078471291df037e02f436880ad0e5620543ba83050ca646145ec5291a2f2078471291df03aa06fc05f80bd016e0164369928f015a1cac40a871f252236ec0179293247e379407081950332021422384410896387a949d179252236ec01781e11c4a) (ReplayFast.packedGroup 6 0x477e369847123b9452603880bf017a1b4439286510b7606fc05b805922920894007822b056e48748c2c4710a1a02b4396881722e31d2c0c45165815a0ef48a9d1530609452623691ce919f0c5c15947258012075c0f1853f04de06fc05f80bd016e016436987251d3e391c7318ed71df6451403880ad0e561cbc40a88050e261d643b188cf1d660adc1598029044a08bc15c84451d0a3bb401992710a1a473c13880670496056c2dd834b0b32178c77b8e671dfe1b34764860511a70c841e448cf84de391c03881bf00b24514056872d102e1db43a580b10da608ac15382b9229245c40c347258a7e1b4c3928e97119e11cc8df48cf919e3ab4115826f1c8201c40df80590da602b439688170eda0ab430491be919f09bc7208071037e02fc05e80b700b21b4c15b8029044a1114773847324a51c9600481d703c61b4c368918507921c9446991df119e39347468e911d161b8c93b48cfa2ca078c0eb83c9017a02dc36986d1044a089c46782b7250a1b8c7278ea724ef0ef42868c80a2cb11d40df805900e202b439887f10f821cbc40287630e5620543ba81e303ae0f248e7827106964a54371927722ca395c2868e66a52b11d40df80bd016e3b2c7528eb50a1a0acc15c83010c52151a93bc6e322ca0ef493b8e66a2cb01c423a86d30da232048b292778a1a3aea469c00903c6075c1e4847504de06fc05e80b70da238cc71c8e2f1c6e38d437183bd056e234c11291648e4b00240f181d7230a0f2423a826f037e01cc3928e331c7238bc71b822b077a45928c2c47504de1b4c8c2827d1c6649dc8859236a4ef09bc0df80bf017a02dc02c82b724f200a41128dbf00de494e92491cea30b11d400481d703c606fc02c8071015a1cc43f887c10e4a477c8c28e551cae1b8c2868546a30b11d40df805900e202b439291df0e621fc43e0872b102a1c7c00481e3017a02dc93b86e324a6143475382b324f20ae48c28dd6a4ef01c405e80b71d4a0acc93c82b9230a3752929c1bf0a8d477e05f80bd016e1b4c212844500520adc90e47258da600240f181d708ea06fc02c8071015a1cc43f8878f22161c92449c56f18451c960df86d30e4a379c4498eca9bcf1b8c1dd839a8e4b1b4c4498e56801314fc004826f037e02f405b80591c16384c71280710e4a477c6f38e15056e00a48e780bf249316ec2074de7801214fc71291df1c261c941378e0b00e206fc05f80bd00b21b446f38e2b247f19448edc5bb239d379e004853f1c4a09bc70586d32406387c449c50d0ebf1824609462b817e02f436892768a7f00240f28e130e4a09bc705807103ce386c0ed8e0d037e02fc05e80590da61b4429f862b1c5619442dd82730ece442c3e28e1f0e6618c623580ac8c570ef470c872504de382c03881bf00b218ac3b387c50e6611bc056462b84e616f414e8e288a7f00240f28e130e4a09bc705807103ce076c0df80bf017a016436986d10a7e09cc2dd86310ca23864715910b1c3e11cc056872b0e5a205440b871f0eda18ac70a8609055918c6392826f1c1601c40df805905f20f245e9923f1c5618c48b24725817a02dc112822b056e385229fc1e5001209bc7058071037e01643b387c50e6602b4369910b0a7d18ae13781e51c1601c40ed8e0d017a02dc1599279057246146dd453f88d6387a1cec6d308e64a4a004c62b0e4a224c004834d025a1a44342839106ce0e7402c853f0ebe0d34924839c8ebf01c436986d116ee2e149548b7e8a7f0d3429f839d84de06fc05f80bd016e1b446f392530ece1d7c3b187c5102a2014399871b0eea1e341ce86e31c8e193432991db060a38da8edc0bf0da202f4326826f037e01643308e4508da1084056800100cd002613791db1c7218ac72a8725025a02f495d929511264ad400486d322163b2c2868bcaa39f45b4139516580b202b4395872f102a20143ba8763060a09cc32986230b76473a004c26f1c7201c446781bf016202f405b805903fe0f1c944923f1dae11d48ab82b905663a9400482bb1baa4594739523f817e02f436886510c9a16ec3298273220a0c128edc0bd0c56224c392826f090e38bc91f80bf017a02dc02c86d10782394c95c8e630ca219342dd8653060a1de4402876304e644ec8ed52b98c421be2449c62b04de02f444992bb257238e42438e2ea577076c0f38e54a57302f43158893252a0edc392923f119e036403881bf017e0164369846d015a1cb43978817100a1bec3a5879f0ec609cc2dd910b1d9614340c2819923d202c405b8059002a10c4016802f088e026c6ea52b7871206123ffc8190ffe19e295ac8cf01b206fc02c92b304e148fe392862b017a1b4424383ad069648fa959c7670f8a1d0c09d52959da2121c72e48938e4a18ac096826f00b21a4434286d107220d341b392951782224c6f3807124922e14954c1bf0da64aa413a87670f8a1ccc056842d237d4aa605f80bd0da216ec31786511df549261a681db247f03640df805902761d043f887652539379e72081db1c5d224e1a6826f017e02f4368853f11261b8c72386510b9239142108b7091271b44449826f037e0164369910b1c7a11c405686ff0e5e003c40292488a7f4a5406c8071037e1b445c2853f0dfd1c96315812d04de02f436986910d0a38cc726848703b60d9c7468e971bce1c94733c6d30da24a541c98c189bcf)))) (q (q (ReplayFast.packedGroup 6 0x14348e38eed25320734038800900b21b4414591fb1d4e02b4396872f0e62205c40287f10eda1cfc3b1878f0736224c76583b501520d2c1b2919b2482371c72b48939dda1b4436a86e31186030c44980cf21a7199c75d8659187d224e36b86d10afe224c72b439b80121b44748839b1d960ed41a590d287373a4411581cd00e21b8c1538387073547ee02c807b235e0adc7488029044a494a145c50d238e4a640e680710012016436880b5247e3a9c056872f0e6220143f887630f1e0a2c8c683b50696434c1ad8e90a1a701648ae428b8a1a3bb436a86e31bce0a2c869866685171b4461f86590caa3aec1458eea9bcf0734371839f07360edc28686d71d22379c1a68e57248205a48fd8220a47f02ec8e3850d25320734038800900b21b448d782b71d220094112822f1cee02b4019872b0e5e205440287130ec6018c13881490696051c1da9241069a3b2a8e3c6d32216471a3b7cadd0edd471e91f8ee700e20164368846b238e030417482f305ea0bbc7608e971da23ab411581cb253d49de3238653057a45528e3d23f00120164368847f0c9a194c94a8ead24ee072c8e381c11da239741da83b123360d2c1b283b71d823a5c882c305220a457293bc6d10ca216ec91f8ee708d601c402c925724ee3a5a94ac6d10c9a194400486d500f60acc061831d245109be02c82b7045e09bc73e523fa47e0bcc17480c10a1a073403886d3252a442c95052a58f4a124a950c0590da23aec748846d04564a7e05691cf0e5616ec40a86470eea194c15e8300a52b48fc177850d24394a4e2b788a8a51b375c16e888d857e223291fc0090dae1b4c36a923f252601f423d8441088a030c1ea928d08cd4a4e28681cd00e20164368846d015a1cbc402876308fe19442dd925722763a4291fc50d039a01c491f9281243948fe753807b235e0adc112923ea51b0324906528b8b7611fc328528180f60bbc15b80290da611ec222523f80b21b44748847f08da48fa137c0ad006609ba933ce2b01b20622926ce1f0c5a10d239ac73501594906712850d1c3d46fe77d850d22871b4c8a1518d8da63b44885850d1d9545c63718546a28b02fc05880b70dae1b4c36a8099013e0074027844508b9434e1458662948f02b4137c72b102a1c4c033400984de0a24004472584fa48dc72344358c1210d238bc6d30da21b8c2868a468c4f15bc869453f95ba1e9a137c0090a7e02fc05e86d10daa09bc8b186271d8d09be004926f0a7e3a8c1378e37238a06fc05f80bd00b21b4c056872d102e1d2c3b6910b1d76495c76382ab8c120ab4155800f071e060a316c0110026062421782ac8a7f002405f80bd0da21b5429f86278e4a193229fc53f04de002493791c5037e016405486272576395471c8ed71da2075c3168e1b015a036439692a5102e14348b846278c4e002493780a90a7e1b448a2862d231a393c1e48bd917a6182438b462d88e618b28c6c1db0a7e00249378627228a09bc8e281bf00b202b439588150eea46343718ead050a452473e518d84de002493791c5037e016405687310fe21e3c313839aa28b09bc004926f238a06fc02c8e631d66076c77d9145015a1cac40a87752542452615d82fc8c4f016413780090a7e02a41dc86268e2f1b4c371871703b64a4a38bc6d3237d18b6369839d08ea076c8df4627a4de47140df92bb1caa38e476881d708da386c05680d90e5a205c3a592a50a1a4ada29fc009017e02f4368853f0c9a02a438b8627077a463476b46278a7e002405f86d1017a193405481eb07921c5c8a4926f04de47140df8059229e09bc004926f238a06fc02c91570da2189c3168ca2a2930bec5e982fb017e1b4405e864d001249bc5ec86251d660aec950471783d6002405f86d1017a14fc32680a907921c5c8a48bd4a44f05449205149a4de0ef49268ea48e2f002405f86d1017a14fc32680a903d60f245ea83bd1dae11bc137800924de47140df805922a914fe0f5800924de1b5429f9227015219941e48717050e0b6a6e3c15124cd1c5e004926f0e2e05440ad8dc72502223415d9148a5034a0470a4dc79da2079470d47178ca609bc004926f238a1c5c94a8dc703ca00bc94582bf111a38e470d929f033a49aa945c26f03ca002493781bf00b238d49468e148e2f016401980630e2e20143bc8301251e46e615d8ea49b8f002413781bf0162016494a81e5255238447188dc723724a2a954c28700114a561438e7ca44f002436a8724a2b31cac0565149801245240f282851cf945260a882851c2122361de8a888a7f002436a853f08ea4514392c88d0cd514fe329826f001249bc8e281bf00b214fc14280ad22aa1cac40a8775251e3a9415d8e728a7f0024137926f238a06fc02c9159076e454c056400984de06fc05f80bd00b21b4429f800903c6075c392864d0ca645247198e4d1d1a3a5c9138071015a1cac40a8775252a4a3c74552958012075c8a48e4d04de38cc03881bf00b214fc74b9227015a1cac40a87a5017e1b4405e87250c9a194c3158e9b0ade108424b5149817e02f436887250ca216ec29f826f00b245247208071252a1b4c94dd10b08d63b9a94ac1bf015a1cbc4028763017a02dc8e7913b2535452605f80bd0da21c9432885bb04de06fc05b80590da645248ef9285056e00a41128445239e01d471e5285a38a38d493bc22b239d) (q (ReplayFast.packedGroup 6 0x1cfc95d8e952216139426c91a9249a160c8e380cf1d7f01ec17180c29d3701f42204ddf8da60ba4453923e886b11f4137c0a900e20164369826f198a10d47688e8d039a442c7658ddf014e02b439688170f3e3a6c9674ddf8da20ba432686510cc216ec76a8cf588424b4a662c6d308da4a6a21ac26f01521b4c3688ddf259a1b4c885807103960164056872d102e1e7c05486d1198a107c75f8cf5183210d40e5807101521cb440b874b24ce137c77b4cf58e621fc43e0872d102e1e7c0e580a900e233d48a54ebf80e2072c02c8e9b8796004c9294cc58da6442c39688170f3e1d2c39588150e26072c054807100b21b4475f8cc51832061c0c48199000601940a48e9b086b10d47784e9b80123a6c9634cc58da6442c39688170f3e02a403886d1229633147704e9b819e4b226efc0a90da61b44174864d0ca2442c32986610b764b446ef8e9b08422f7a6efc1cb015201c400480590da602b439688170f3e4b4c2108eeb0862112c6ef88a70192030a969c059015a1cac40a871300ce00148e752d1839601c402c800700224b4474b8e9b08424b4c05652d580f60acc18ec31d01854b4e054807100120164395872d102a205c38987a50e96019424b915b030a05242b48e4d0332033c10d52d18026072c0388059239d09be054807100b21b4c234826f1da20734885847f1d96029c056872d102e1d2c3cf92cf00220622967c43508623a9422581811ba93bc63718ee699eb1b5c36986d10daa3b843718543091210c467a921d0302118a770cee71d5a10c40c0844b1bb509be02c80a908fe11a403881cb015a3b8439887f10f824b3c137841f039611a48d491711c4a137c7784ee18e5a205c3b6874b039601c48a1914b0c5a3b82967c6d30da24b3674b8e9f25971b8c60c426f8da6442c39688170f3e02a43688ebf1dc209bc662c6e3198909be0e58469018202ec054807104dd3b8639688170f3e1d2c0e58469016a02ec0548071228610c422384490896061c7708de30332013c04d426f84de3b9c21a8eac9d7f1cac40a87131d7d4b261e38218a58f1b5c2bf80a90da63bec95ece63235b15bc60643b989b2160a054c009077202a4053846f258e46b437c40a981520ee495e92c50da648ac963910b08d63b2a915c6d10daa0bd491552c781520ee4958c07100b2139426c8e1b1d9e07240aa841f25614b1636986d10012159c36b86d505d2442c26c923f0c9a160c03b8661233637542318ed51d96112c21088d49d571b4436a8eaaa5871b4c960c07d08894afe32986d1187618a48f352bd88fa02a28f3d1e718614aa632c9154a4af0d343048b7ea46b0b9406142ab8e961db41554d398da21b542378eab22850ee6369910b039602a41dc84691a72139426c8e1f1dc6055491a92a108de3bb291ace1f252a3a4269cc46b0771172e174923e80d301a469c81fa87730ee40e580a900e20164056872d0e5e205c402874b0eda1cfc2e582ab09ca387c06c84d9026a055477145cb80e2072c02c80ad0e5e201439f80a908fa4aec2e58e95255246a42728e1e8b971b44179865124ae172c91a52bb80b246bc26c80d9026a055477b525785ca495a954c6d301521b44004847d0ace15a41dc807103960164056872f100a1cfc39688170eda1cac40a87a51d2a08ac1568429235246bc8ed86470ca643828edc05923b546be2728e2aa353072c03891a89d7f016400380668557072c03882aa9d570bcc32686510b9619aa1dcd203235e11bc0e580a900e20164056872f100a1cfc1dc926f09ca385406c84d9026a055475543b98152471c95480a9039601c402c80ad0e5e201439f83b91d2b01642728e1301b2136409a81551d290ee603d8059015a1cbc402873f0e5620543ba839109ca136475f92bb056a0ae41dc82fca5771cbc402876300b200a411282730b7644ca75fc05925123afc70c815502714ae632c8300a56f091c1c282fca56b08948e752a980f602a400482e3247f1b5c36986d108fa159c06184d9019e160a8e3c07103963a1c272923ea35f02a48e38eed08d63acc03d91af1d3e072c03884e5235238aa8a5c72f100a1d8c39588150e263acc03d91af1d3e002402c914b05c6089c93882b704e20524012834b069a051c71551c78902471c950c2f324ad471e00484810396471c27284d923f63a1c7558e15253f055494ac34d22d549e624081cb00e213948fd8e87247f46a470a51fb8da21b54177922aa38f1b4c36884810ace072c03886d705d2139426c8583019e030c03d8ea71d0e385423591a981b20d3437f40a98da6442c05450d38c5e30da0c0c2e324f102a60548ee703023b448e386f91daf00248d64de785ce46a20c0d1c701523bec239807100b2072c056872d102e1d2c3b6818124de0aac7564181a38e02a477d847300e2072c02c80ad0e5a205c3b68e9703023ab4304822b0559060605491c71df611cc03881cb00b202b40c08ec11b8f1964056872b102a1dd4213c3b90609060603d872d102e1bec39588150e3e02a4038805905c649e415982b71bb60ae4112802f0516020c21381810029224e1a583b487370f54064846681531b4c88580a8814f029c76b428b805e021a054d1c70a1a4a640e680710012016405480ad0e621fc43c7828b24723b2a145c0b30a1a3bb436886d50dc60a2c17290d2851714346f38eec8153) (ReplayFast.packedGroup 6 0xd4117802b07a638ea77bc0110012139472080590292051c1a584df04e2151471f800509f2019a67accf51c55379675d8ea30c123b1a1cdc31108fe3aac23f8311002200243698ef700f245e48cb81970332038490682ef0736028c0e781c51de238646f28e151c1a136401891b51c4636ec92e82bf083e49aa1cdc31108fe3bdc03c917900121b4c0cb80e1241a0bbc069805907363a1c7098df11d2201cc0a681350e821fc43988630873711fc369800906223bdc03c8197004e103c23f86d300120c4477b807922f2065c070920d05de034c02c85bb073644ec039822b0ece476c3e2874308d6387c882c34d02750e6e6fa839b1c293bde0088e3d1c663bdc27284d91c1638fc0e7929e9def00448fd8e35045601d471b80590da23bc472091df23b649da220ce911c3e38041cdc34d029a45aa188c01104fa1b4c188839b014e110430492a288830e6c77b82e31d490e6e18880090dae1b4c36a9105242a49bc1729143240201f42208445073648d290ac6d322160c44882801104fa002402c86d3242a01e48bc81972286009c06980e105c645dc91486091d22387c700822b069a053409b87410fe21d949248276a45345e47538e15039e47ba8bbc0591c563acc74f81cf069a45dc8e651ef8da601e4004819701c2034c8bc801104fa016403a84730c123a1c6fa91ef1c29487639880aca42b0024900807b05c60acc904c3150185450e36b86d3228548060088724a38f38549138e4ea20b0a24008847d1de20c4406080bb00121b4c8e39179032e009406980e1056e442c88251ef869a05348e4510588d2004413e8059220a01cc056872f100a1cfc8e686091d22387c2e58e00a39b01647158e090b963a7a882c469018202ec02c805f220a3a1c70a8075069a02b48e69214a38f11a406080bb002209f402c86d31c8e442c91b8e3d0592060415980751c6236fc15c80ad0066112c8f78086a297073c7158e1f19eb182470a45cb869a4822188c01100121b5c36982e919ea11fc2e582e9002200248e0914b062248fc662514b8da20ba48a5864c86231b44174847f0c9a19442dd85cb0022002402c86910d0a48fc96a83111de2377c1b39179250a38ca8e0c6d70da61b5403c807700fa36fc23188df1c79452e00483232469172e174801100121b5c36985cb19eb38e403c9197032e038423f8cf4a28701e48cb819701c233d68a580c28b9711fc950801104fa1b5c36986d52216172c03c80771c7a118c214889e8b971b4c23f910b0da20ba432686610ca216ec8a180730022002402c85cb01863bc466280cf015a1cac40a87a523823a4467a8eeaa38319843298621002209f421490e10926108477c856f252d46ce0189163829a018a8a1c01100121b5c369914324de38d403c9197032e038423f92352297032406781bc9def004400486d31c723a9403c8ef6a2870ba400880090da211fc328864d0b76172496a921d1c6a3a1c758807508d601e4210923f1de24b4a882c01100121b4c71e8ea71def47040cb4ef1839e074c71291791c813b2602c91049d2b1b549144e1b877a2f2a6efce671d91350e1de8ec89823458c763479f88d247ea316c0591de109be32b8d4281530ad415c9154802309bc05486d30d221a14008846908de11ac66291431a7248ac88584e51d963a441b38e1f01430d345bb401184de004437c826f0daa004433380a90da630446ef8011014249bc0388059015209bc36a86671822452c0e580ad0e5a205c3cf876d0e961cac40a87130da618b2050c7db0022304413786d50cce02a403880590142029c746914b0cb2494c03d85bb22aa473c15c924281430044608826f0daa199c05486d30142377e32c8c148143377c03d801100e20164056872b102a1c4c60891431d3e0284033841f1dee137c8d48e2a814301c402c80ad0e5a205c3cf874b015200b40038003000a00bc21881851c36378c2238199057202826efc01100e20164056872f100a1cfc39688170f3e1db43a586d3015230448858ddf1d2a4aec8e384e5235249328a5c6d3014e3a9432c910b2365386e0388059015a1cbc40287630152455c138834b1ccd377e0388059015a1cb440b879f0eda1d2c39588150e2609bc36a80110cce02a4369875f183218b68a18eb30c5a377c60a848b0861306636986d10cb21b8c6a14c1184de1b5400886670152452a008c01104de11fc915401184de004423f8eaa802300443edc1cb039223dc06dc4e51c350046310826f015201c402c86d30da21b54056872d102e1d2c008866b0bba304c60c818901ba036c2e48c110b161aa42e087ff0fb500460388059015a1cb440b879f0e961cac40a871308fe02a436986d10c8e377c0c48c150022003c24591db08624802929c6591a7546ce76586091a7d377e054807100b2377a8a5c6d30da23b1c6098c190c4a305269dc6d30da2350c69f862f1a753bc606080bb056e0acc11282b923653b8636986d125951d7e3698ead1df6442c3af8ee691bf112c46f4de7a25207ea6efc1890006019a47bc1cb039a3b42137c28900121b446f3826e8e2f23dc0564435833a1c5a137c26f086a377c234846f08d64b148a14ddf886a4ac4137443584de02a4004843508de11ac6ef9142886b072c13780a900e2002402c86d70da61b4421a85671bbe02b4396872f102e20143a5876d0f3e))) (q (ReplayFast.packedGroup 6 0x11ac056872d102e1d2c0c18199062e451271ac0091c6a0d34733c29b1b0138d6115805d017a02fc36886510b7606fc3698b7f16ee09dc216916c9c4b01c40df8e871c2a11ac704c05d069a1c5a6eac6d70daa118c0dc88df1baa0d347268e091b9537567068e091b7507a634886851c460d9c05080090d1e07a46ea8e251bbe433c02190df09cd389605f86d1017a19340ff831b2289375636b86d508c6375446f4e23814207940eb829b1be1382e6ed8e5d1c13067422589ec9be31b5c2bf80090da6433c6d591ad1b11237e3698b7f16ee10a45b941938012237c6c940a1814200240c940a1815201c46f880a100f60b8c15982b903020b240e5829b0012368c3edc0091b6611cc6c8805d0fb537c6050847f05c61b4496a864c8fb700246c68d790e8300e42258311a4ea021a050c0a10fb63bdc71c40a180120c4405087250e820044348868506ce1b446f88e911c3e3bb402e822b01b20d345c28b7f0c5e380695982769be31a4434283670536237a6eacdd5078e377a6eac50d24820d3474b4d3993b20e4c4f448df801236446c092571b651d060508725062200246c98ea51d0e385402e80d9069a04ec3a087f10eca0a4c735822704e1223e3718ba881431a44342831106ce002436b86d505d2028413e8e391c7a36147198e0b019a0d3423f80c300ee223c8e040a185d21a44342831106ce1b5c36986d10daa11fc32885c9014248fc2b3807709b2118c2c188df1d963b546ea8ecf0896107446a48df8da2222c4618393078e225a050c2e90d221a141b386d70da61b5405080cd018601dc2318d391d96463446f8dd49a731b4c44588a7116e227c9208429069a3a42050c6910d0a0d9c00486d31b2236046cd90cf0141223e2318429111d261e0ce8de28c5b1b5c31648e1861e030a316c57f0c59111630492bf186d0c4622283110536172a316c6d31dc24af22e5c0090da6368c6d9860918261394867444585d21114067847f0186139400b85cb019e460a2e5c0090da6433c453444585d2002436b86d5088a09f471e8d851c5e033423f80c309ca01dc8e0857f1c82118c214856f11c111161748311238a1b4423f865109ca16ec2228e971dce0174115846b239d111636b84e50afe0ba40048445219e14340668e572526030a222c6d709ca15fc17480090da6229c60680c309be03342b58da68623002414d8d9283270a6c6c240a98012004614d8d9a801302a42e580a900121b4c368898700fa00440cb8027088a030423c83b1076a121c1db834b032500464c3807d062202a400880090da61b447198e371a7238d417683b1076a0adc1db834b005218b42224d398622004471b8e33130e02a437c80a900121b4417a847b07620ed432683b70696194c7644987930e0c440548d390df11ce63f887389a7302a400483110da20bd41d883b5090e0edc1a58193090248aa0c9c6d300f200240cb80d3232e06648bc81931a72489c0e88e5c9a7338340e38e24930f0c440548011001201643688e331c6e261c03d916905da0adc15c83b1076a08948c54987802202a400486d1240238d417a83b1076a0edc1a58ec90ca6484a0c9d2030152064c2e5c0090da20bc48e14441878249920c9c31101521be40c9846901520c4491541938152110491c86d300f200240cb80d3004a465c0cc91790152016436883b1076a121c15b83b70696064c8e38073015a1cac3978815100a1d4c39f81f502663832220c311002238dc71e8e3308d6004471e80750152002402c86d1015a458439792011c6a201417a876323fa0ed2188ced701531b4c05492a3002202a43b58e390da601e4004819701c237f40a68311247a09f403a84411d1a49bc7528609014e172c95681d11da21cee2408eaa8b9711a4950444180ea0044054876b1c721b4c03c8009032e03846fe814d232e066491e89010e2a205c3908441038639548da8dd508960212220c0a900221dac71c86d300f200240cb80e11bfa05344808713102a1cec0698059026902a6369910b01510e6e32c84928153004413e839b015249bc900917922960e6c054926f24021b4c03c8009032e0384188917900b2110470f8e011d4e00c40a68073230e02b42348d3888830e6c054926f24021b4c03c8009032e03848bc805900ea18c4008827d24de33d402c872b102a1c4c2208609236637d2220c72b102a1c4c02c91b31c1102a61cd83110022002436b86d30da21b54054807922f2465c0cb80e10882073c0e28ef11c3238ac70f8e0d08fa159c8da84d90416199c2318dbb1c461964225925d130d1106188839b01521b4c03c8009032e03848bc844107360c4405491790d221a141b3913b08d6491403a86d300f200240cb80e101a645e402c80ad0e561cbc40a88050e261cfc8e685cb1cce4a9c70991631be1399e03a8059015a1cbc40287630e5620543ba871f0572004413e830122ae188c73391cf04ea10a40028227069a021c70882cd1b75172e02c8e191bf2172c745513b8da601e4004819701c2034c8bc91ef22ed02a60088e47240238dc71e8e3300ea11cc0548ef7839e3bc471dc4e51c1502a603d801104fa0164056872b0e5e1cc440a88050fe21c4c3ba87630f8238ec705834d0e2e09c43118225015138ee03d801109ca39043718e3b004a0ad415c92b89c7701ec00880591dee49c40318e31005a) (q (ReplayFast.packedGroup 6 0xe743ab87f10e6202b4315c05b09ca384a222c3bd039601c436986d100ba111423980ad0e5620543a9862b0e5a0e742b3472d80ba01ec06082b30572455a315c473001246a42728d80888b01741de81cb00e2002436986d11b660bdc2b3839d0eaa201439f91af01b244121cec569018a010c0fd814900d90bde02e807b01820acc15c914e83f314e436b86d30da206e40f480c10ace15a40fc8e4d1cc60e748d484e51c1907e60e58071077a0bdc6e5819d107607e217bc1cb00e201740fc819d1bc611cc3a541f98da607e2137c0a10792020436982f704de0ef42228e9f0e063a5c28688c9030d09be36986d10daa398c72e850d0dc60a84332826f1cc111161e4844508e601740e580711b8d111677d850d1a850bde00486d30da236cc6c490cf1b560ef43718c80853f0f240048d971d16394c6088ec700ba061c14f8ec0854f0174139429fa352139470c41e980f61b548d182b2830f072c03886d30d221a14368850d0dc6377c640836702d6265c0f98543015a45fc3e040a981420f2404082f7032602a40c381e900ee031423e80c283d3028404083c903261b5c36a82dd03720a7c0f480a101020f240c986d703720a7c115805d039601c415382ab902e1cb431842a780e21db415582a7057e378a14fce4f1b9e0ef40ce89e8830f00246d98d931b12182492740a9814202041e4829f0152061c3158e9683271a4434286d11bca3b1c61d8bd30dc62f0426d8ec08103064c36a80a101020bbc368922c83271b54050808100f60bbc15982b7045e0b840c980c70ebd064e04082ef00f60acc15c80a1039601c40c98e911d76395c02e83bd0f3e455a0c9c0a10daa020417786d1245a1b5403d82ef05660adc11782e10572072c03880090f3e064c24080c3018a11146cb4193839601c40c98445018a1d7e23f80c28e831924150866a888b00246c88d8900ba4aaa0c9c6d70da6394c760850d0afe46b2040c081017e1b4405e8651032619320f4ce4d111a372a0c9c0a11d29020605081cb00e202047488ea700ba08ac0c981e9001211146d14483819601b20f4cea71d761b5c36a82dd1bae0afc153876d102e1cb40568463151a120c54541938012368c75d86d70da61b441e48e57077a1d04062804303d21b4c5e586d117b200246d186d71dce14ec5e681930af91d067538ebb0daa4a3226dc4e506cd07e60fc8a0f140e1d5c216925e853f1b5c36a82dd03720a7c26d87410a1a39744468dda8e831b4c5e58a91077a0afc6e144db8da6394c6e98ec1033a14344f8429f8da63a8c6e78e4f1d5a06741de850d140d02a600486d31b2e36248678e1a8103028436986d10daa02a414f8081086a12042b384db0e821f6a26dce8b1d0e1b5c36a82dd08c6372c22582bf1519020614f80a11d1602a436b86d30da20f240408e4d018a010c1de8bcb0a1a07a474b429f814202a436986d1053e10d4240856709b61d7c3edc043019647ac105806c8ebf1b543a0c29505b5136e29c86d70daa0b7423184db08d61d043a5d1a923ee36ea3a0c46b0196112c8d48a8d057e0b0c70c92331cdd136e2359278886b10d4222c043019605d403644358dae1b5416e8463088a136c36a82dd0da6374c6ed850d086a2a4226dc6d308962a345f882bf0a1a3b02222c6d505ba1b4c7518dcf1d5a14342258ab9086b0a54902429f814202a436b86d30da20f2404080c50086061c0f4c4810ace160c0c9c50700d9061e062805d039601c40c9822b0c621cb440b874b0eda0a9c15c91eb03d206640c3818301b249020f4c0c523f1064e36b857f0da63a8c7278ead077a14342b78c74810302841e486d70da61a4434286d10daa118c0dc80810902159c2c184db06ce3752040c6d505ba1b5c369857f1c1614344f88bf1181a2f2c548808103e2370a054c1cb00e200246c88d931b2e0174235822b015a1cb439888170fe21d2c3b6878f054e0ae415f82bb1af2363403b804d015246f40638d7d0132035c0cc81828153072c00486d70da61b446c48df1077a12042b383990b060d3426d8d808143028405b80bd037e02a471e8e3300ea01740c987251c8e0b240c082b308e638c46df82b90e81064e719805d1c7a01d40df80bf017a02dc36886510b7611ac0c992b5056d064e71e846b017a02fc36886510b7638cc0df805d250902a6054819300120a6c6d14193814202f405b8193056e00a415982b903020b2434281e900e206fc05f868d0fb60a7c2ed840e832702843488685086a0d9c0f481930d1a1a1436a829f0cc6176c3af84450d1a1a142ed86d50cc63a7c7158eff069a2df45c085e716e11d7e7598e871c4a16f4758462d80121b4c3688d911b0236cc8678dab069a223a21ac1e9014202c405e80b703ae079431691e50ebe006c02182b708691d7e058813f00d910d63698435119e1d7c77089f1130e398a467c50d237e39746ed8609033a27e221aceb31b9e393c21a8eac8c5b00246d990cf1dc236aa315c50d0c5907a603880a1037e02fc05e80b70da218ac328864d0b76194c0f48e911dd601746628e1f1c02233c7534e01869a036402e822b1c0133160df81d703ca395c7738cc5015a1cac40a87a522b6107426f8ee283d3028405f86d1017a193405b88cf0d221a147118367014202f405f86d10ca216ec3268071037e07a40ed8dd51c4a38d4709805b01b2) (ReplayFast.packedGroup 6 0x2840408e3d0326036c0fc86671c8e38cc0048d850d1a1a1415085db077639120fcce3303f2076c00483991b0907e636986d103b612042b38e3708d600246c280cb00ba01d471c83b704220a5471881f9039e38ea0fcc0091b0a455c22282b923d636fa06dc193010238cc02e8e3d00ea028471c8ef11c82036c72386e31c7a01d471b80091b0a09f436b86d10daa199c60c92510cb210a43958d11102a118c3d2804321be43842b58e3e81b739048ef8e391de238cc02e80091b0a1b4436a80db02ea0a540fc8e310cd6089c8e782cd0b7602f432441f980120a846c240db9c723bc471b805d1c82494439588150eea00246c283b701b60c120c9c0811c66017471e8075014238e471b827d079238bc0e283bd032607e43928e4700f611cc056872b102a1dd48ab928f0572188c95a82b483f338e4719827d03f20e762168d4283f301d40fc81c500ba459217bc07b218107e624086d10ca6196c32385c91c89064e05080811c720f247198e371c5e38f403a81c500ba39048ef80ad0e5620543d283bd1c8238bc0048d851c7a09f436b86d30afe15bc63a842921c2036e32d82a11c890206050807101023b2c74681f9014e492c0c980db0012366c14a8e73044e01748e785bd21ad064e0c981f99d1a3ad40048d9b03f20bdc14a8e7285ef1204038826f01b7072406d426f844e11ac02e86d10c62473c39585bb102a191c32887750ca60bbc8dc830083f33a3403888f71da211c40048d9b052a39cc113805d0da21b548e785bb03f20bbc3a041f99d6a39cc0048d9b1d4a0aec8aa865b21ad064e0048d9b1da2143415080a71d6a1a3434286d50cca176c76a86571a7502a61778650810301c405080090396020405481f903b6064c6d18e911d763bb402e846f0cb202b439588150eea09bc1cc42cd81960bda137d2191d75064e0508081015207e40ed826f0012064c1cc8d908327028404080a903f21b54333826f03b610d42398193059a19f434886850a86032c0ba82950542086411085770d9e0e740d7834909b60e0a1cec05d00f6072c03886d505c20ad411291cf235216f41ce454380121a44342865909ca0d9c6c0834d1701064e0508081015207e413781930daa199c0ed843507320a7a21ac0091b660e66065817505ef08648f1806c84df1b5433381cb00e21a3434283b704de11cc16682f70542176c32c8399060a1df43e287330c5618c21ccc68d0cfa0a5436a82a10b661b441bf836d073235d46b08d6d178617841a6839d89ca38a21ccd0d323cd0bde0048d9100ba02b432c9152859b1b5433380090d1a1a146cb8e8b0542176c1dd8ec4853f00246c98609174d09be1db86d30da2076c0048db31d8e3a7c065829508d63a1414f839d1bc60ae415d91eb1d66084417b856683f30204050800903f2368c7768ee70dc60a847768ebb1d221a3434286d10daa0e620fcc26f015202040508009086a07e41668dab05423a5c34686850daa19942ed85ca859b11cc0e586910d1a1a1436a850d0dc6377c1b381d702d20b3403880090c5a031c10c8221033206bc2b48d7d0a86035c3e381850f221d42316c6d30da223b40f480b3015a088439885690fe21f042a144358396002434886851b663a7c77d80cb00ba4a642868ddf02ea0a541a583671d0a075c113822104e215a43b387c50f861502137c0810142002434686850da21b541378da31d223aec7768ee70dc60a841ccc6650bb63bac32b85bd1ad909be05080a90102002434686850daa07e41cc826f1b223a5c166c2a10cca176c21a426f87320edc34686850daa017413782cd054219942ed84350b973be41ddc5bd23cd0b3600490cf1b561b8c1b6862d02d2075c36886d3132e01ec00486d70cfa1a443478147004a037c26f82b51afa13341668d13069203f45a8426f88e609bc0e580710d1a1a1436a83bb052a0a8433285db086a39f46ed8445858e455a21ac6d30da214343718d3b1a82188c69e43bb8012433c6d580ad0e621fc43e09170873309bc1db81cb00e200246d98efb02ea0a5494c829f1bc6010c00484831b650a7e74282c7073909be03d80091b2e032c0ba829504de006c021925b056909be004806d1b2d07e6050808101521a4434281f906ce10d431641f98152020405081f9086a172a0fcc009086a364a0c3c2bb152102a604080a10d221a141e480a9030e3a4475d8e57077a0a7c77381e506ce111470f4187815202f405b80a10792020400486910d0a1b4436a818703ca0d9c0fc82b304de39346c48e631c1a0d345b78bc105422e143328625170109be15c86910d0a0d9c6ef81cb00e21b4413783bd17a610b41ce83991c26016c181862517b10e7674f839980ba455a137c6910d0a0d9c745928907762dba0fcc6910d0a0d9c1e481f904de39347278e6324ae3832137cddf039601c41de8bd3085a33d402d80ad0e621fc43c7826f0c121114743426f83963a7c1a6839883f33794943418781420f24040800904de365c7458e5318223b1c760805d030d02a60508081015207e214fceed0da21b8c5ec41f99d76395c1de8eed07921b4436a8bd317b218943338bd4815302841e4808100121a44346868501520a7c13781f9073a39346c48e6309ca0d9c706834d0542176c73085bd16f911161a68b6e873b072c03880090da61b441de84451d3e3644381847d0ace))))) (q (q (q (ReplayFast.packedGroup 6 0xc4603783108f9701748e7471780ba1c5a3e3c04500d91f160e191a68f8743d427347c187b643f2053c05d014d1ef6236915a8f6711d48b847a980de49aa3d1c69b21dd1e860e191e0851701bc145479d8012433a3cbc6d321e51e5602890dc80cf0164033406380b2018a032c05900c9060e038818284e30174138408780de021a044c06f01110aa603982a8830b01c40c2408380de020a219c075086509de02e827684eb017413a413b80b604ea09ac05b026904de02d81368273016c09c413380b604ca218c075086102160378084855b01cc156439982d20e623c9c80d0fa51e4640c87a28ebb20143ae478f902a456237bc8150ded1e3640a87e88f0b20543ce477d8f2a1e4a3b8c7950f091d1e3ca87468edb1f343e5476b8f9a1ef23b3c7cd0f650f463fd83d08ec71fec3f3475b8ff61f723abc7fb0fa91c0640e87008eab20743f04753903a1f623a7c7910fe91d2e3c887de8e931e443e347418f221ea239fc7c50fe51cee3f887c08e671fc43ab46fb902e1bea398c8170eb519e640186788e5f200433c47018ffa19e21e8c79707a1005638080148df71bec00a46f78dee0052155c05905551cb602c81c102ae00c40cd82aa8e5701748ae472781b2016c8db470f8da21c3a392c07b22250abe03d82ae868b01441a2443d80fa10f204ec077013916ce34e85b286931a841a4443f80fa10fa15bc07b056d0ac603d82b0856701ec159472180f642fa15ac07b05691bd636886f48de71b4437946ef8da21bba376c6d10dd91bc636886f08d9f1a6c36744cd8d3e133228ec6d30a39147e369851e8a431b4c290451b8da6146a04dc0770135026603b8098813f01dc04f45b18d3a16c22dcc69d0b7116d634e85b48b6f1a742db44d38d3e134a267c69f099d132e34f84ca89a31a7c268419180f206420cac0790329148e3698522807b109401e470580122b6a381c16524f519f602490de8c6300246d5462d8012369a315c0091b45172e0048d9e8a8700246cb44db8012364a222c0091b2111060048d8c886b00246c4442f80123602216c0091af910ae0048d84873f00246cd439d801236ba14fc1d7053d0aae9368062853f05a40a3416183ae05843bd40698ae2107c03442738b7647a20b3c1d702ce051a137c61d05b507d60fa819d03363da20facf8b03423f3a0cbc3bd05f906268ea876c830f0ef48a440ad80e2062405682ac81b7159c2528520815b1dc43a740a7839645741cf8763100a1e3201ec0110882004401e88b281031e443d0403d85360d2c01e801105ce1b441e083b103ce002436990cf182500f601e801105ce1b441e083b103ce466c941921100ea0204164818122d20ae414d80091b0a36248678d8d1af2036401c819d0106061438f88150e91020600882e70da20f041d880b723364a0c908829b001236446c9860901b636ca01ec011250600247334011802202048bc8009007a368c7658ebb1c3e0a3414a805b1d2239dc1a6822704e21d9c3e28727014e07548da91971bae066403782c70072020a053c081002200f40048da3051a3a4476591791c3e0d34348868506ce3aec1e48e57077a2dba01ec0790da60a7c14682a1052a00f40ea80cb02ea065c00c806c807b45e40c9807502fe1b44056876b1d1a395475a8ed51ce6070c113803d227202f405f81e11da211b48e785bb0b7a1944053403d844e01d40bf827d01a603846fe803d030e473c139842b0775061e03a85bd014e11fc13740ad879245e40c986910d0a0d9c14f807502fe09f46ef842d085e10a415581cf073a02f405880ad1c9a0d348b6929c815b073c8bc8193086a48ec0c383bd015a455c39582b9102a49148f58753033207d221ac1e9086a0ef49029156886b374c7378ea3058600e4188439da2f2064c15580790da6065c06980e1073a39347258deb069a089c01e8271077700543828766873b1b4c03c819701c2465c0cc81cf22f2064c0c383bd015a455c39582b9102a49143a981f583ea052c6f782bb1be9061e0c98e8b1bf239bc94482272302061a155d1791c1a386470881c5077a455c15c82bb248a385214fc07502fe09f48bc80091b36365c6c082ab00b6073c1e48d89053e0ef492282b9073a455a155c07503aa465c0d28199236a45e40048d971b0235e46be805b039e00dc1dd808305561c821ddc00905720afc9228d92853f01d48bc80091b2e36046c4805b039e0ef414f8d7d01aa052c1dd81e11b5611c48c943bb801245e46c0805b2322465a14fc0091b26365c36a923b1af20b7415f8a8883f301d4318857123321caa0c3c0d5029604ca008c289010245e400486910d0a0d9c0c3801103aa46d48bc829b00121b5c36a8d911b4636041a6846311bd061e0048011010245e4348868506ce0a6c0c3419380b60174709418782fe09f48bc807900121b4c3688d911b4636246c0805d00ea07141a680db1b6611cc3048d93248a0b240c082e3056e0ae46c68d79004a00e41889139085207845d486e31b55036e03a805d00120ba423580ad0e5e20143b180db04ee089411582b71b25036e17486d125150206040828d0326036c040926f03f20a7c14280091b2e1b4c36a8d8d05b6061a1ccc1d7059b0d7c0a3429f80121cec86741f98012365c6d186d51b66199c14f4193810249bc004828d1b25036e14480808143075c06140818daa) (q (ReplayFast.packedGroup 6 0x16c3038609204e4104480834f04561c4c38a86f710b6040425b84b307a119e67bd8f7d1eb23c147c28f791dae30421a8c0ed226e15741d6423981aa03647ac40d7869607641e1869702f21a2c0b484e708fa05bc11c835101ae3ddc17383aa84e71cdc08040d782d21a2c34b817903b2139c23e8e0105ce0bc47fc81751e420f0c771803105da400c0a4867904e6087c06b81a71fdd19e634581d906960f0c3f845bf8aea06c410f427380e608ac02e80630e2646c437b827311f50d460ec8fab1eae0b9c7004239869607641e1869702f21a2c0b484e71dc605bc0ba81491dda0bc417682391f4e3d5c7d48f0706a21fc410f4351869607641e1888d1f6a11f434183290d220e440d381b11f4603741a886de81bb018c06e871486a300cc01a8fa510023eb206ec073045601740318713236223ec2dd86ad0b7e0d443c487ff01ba47a437d4239869605a434b81790d16139c7718eed05da0bc40ec83c3111a05d40a48391075a1fc4370855d043e447c11c83cf81da44da11cc19906520f3c7818f7504723dca1e7c1990d061a440d886df079e402478f8fed006219e406b871510b6040425b90050e730f4c027845b013a186c20243cf86521fac01882391fd640047ff80d70cf21c541e7860922163ff233cc0311dcd0f3e8e5885b1d9204047fa84b710023fea11cc03100b2240411587130e2a481c8d8885b11f61ab41a882390e7201cc2c5910b1de218247f9867901ae0f3c37b4ef19fe2405c33c80d7096604023f5cf271e3a08ac32c846f0fd618248858f228fd71a2c34186910d2e18d43f591cb05523b2415c8f1b046601341a0809d0c3209b2776c1d91dd70f0c1d54ee79202019420f8ffe9dc70f0c0ec834b1dc302cc1d54ed78c12442c7c04ed580b6464a768c6590ffa0c04223844b057e44348174803a08a40c432c82bf06011d3606a81a103070724401874d03051fc61d583ad05ea1fc2767c5930d7a1a62765c3190c3a023c16e418985fa06249314ec984520aec1544e9188ee3a42763cfb109b23eca762c1c323a604e2412c1df05da0eaa3b5c76b104a1eec3b186250c1619b43724ec18a6e025c0de4ebb870a2c1a75acb0707162a7a759cafb1d630e2c5494ead93de0e245e44eab8b0e1682753c52d0dbd3a9629684ca9d471a8c8974e9f894a1472095c0e103210496095801902493a5e31286e69d2b127c2654e9187b6103a746c59f1d171e4c3f244078c2619aa1fec3fd003a101a743c455080d3a1634686de9cfb013c22a83d507fd39de29d85729ce7149c24f84cc9cdf110c3e8859f0ce612e2735c69d0dbd399e24f84d09cc7099c1a44e61812e119a72ec3f509a1395e24e84ce9cab0cac1c983509ca712742664e4f87ea16da726c6a10dbd183e312860e9c971afc0a0850309cd391e2c8802a8a2314ec28847af8f5e1ee2722c2ed0761390640486c69c7f046c2684e3d8b22163c0154e3b89da12e41f184669c73127c28d4e3780ea01cc307431d86160c7271ac6410c7e38ce100857e9c6319040614201841e08040614e2f823a0d22715c2f50c9538a635b86f09c4b13fc2bd4e2382e606da70fc31b0ccd386e03a80731c29386640587e49c2b16243084e13823a1332708c49b0a25383617692469c1701d4239878e9c0301dc06380c29bfb14dc88a80c300ee06e26fcc5290a4137d6027809a84473a6c96083d5044537c601a841b00cd37be29881bc9bd7010c04d455b8ab63796252851a9bc7077407381909bbf18742324ddb81da06426eac1cf069a04ca608c22b18211dbe115876e9ba7129429285490a35372e07081d5034a06423f4c2bb04521fa26e3c1d90441370e01980669b7f17442ea86989b77165c34c4db385223fda6d7c5330d3e1b7a6d5c5350dbd0d861ac83611b4f0f7c1ee86989b4701cc8ce485d90ba0a9a6cfc1b10dbd366e2a9857a9b2f12742654d938c7e1bb26c8c22724e221741384d8d83c6030a6c4c6b70aa61bc26c2c06524d202126c0c02f00c535f630a86de9af3185c16f4d3b83ce34ea6b6c05507fd350e1eb84028c9f1204327472f8b7a195c31943d187a21cba69dc2f521cd09d68be82748c9f1bac327480d85862032689c533099933d6201861921c9331601780630e2646ec4594c3b87a60ffa60cc029080130464808713240e1ce22b6c69b0dbd07de2b681f7225204d2606c5bd0cae441c1534bf18f1e4a92327c2f50c9d2f06012826c91bf237c1d54739857a0aa200ac1010e7200523b7c2bf005e1dba5d4c035082a019a5d3c2d70dbd2e1629986de95b708cc1364ab995ba019a507c47f21911ff620f87fc940f1c4c8dd8134932f1a8434d8382930f1bac1d848ed875a0eac35b88df85ea1bb2467c6b70dd923260f1877a9167072406c8134911f43fc09a488d8dd60bd41d9483b8f6a143a40ec3b70755206620f9290902f16b440ac3d308051dbe154876f00c5203601c8229010620168f982a89007474409a43d787b20f5c34c4801809a0b5c22d809c8e4f018c8a687268ffb196423784928ff7076411087f587560eb417a87f38d6e1fc62a986ec8fd3483c15447e7824e1f8629a81b88fbf00e416387cc8fbb00e411382c704e21d848d891ff0eea020c17e8199076e43aa3edc76521fe04ea3ecc1510e4d1f5635f83668fa7036409d406980b201a23e6c06f23b1) (ReplayFast.packedGroup 6 0x190c45d8e3321553fbe29890aa9fdb3e945c04feb8d42436a7e6c2170afd3f1e0dc8def01c244da7e0c47b07c210fa7dfc5531c493ef61008fa69f773eec7de891301fa28da7dec0f701fe262a7ddc93d139e03e459f4fb990121f442cf4fb58c723ece35a86ec9f631a943614faf893a3eb635f86988ceb19d419f4fab87d23ea62c4859e9f4f14c42bf4fa58d720e843784f8d894a3a4428d478387ce17bc2cf46718bd619c43ab85a10cda19d43629127067d19c63c1880f067e19c43624f8b83b204c23b5c53b0ed619cc337860b22de1b923b5c53b0ed63dea7c4c6a30d853e1e1f48e6e9f0b06e40db804b01393dfe3128e8d8b123a343054f7d866204341a44f7b8a76143a7bcc6230b16182a7bbc61d012e0b727bac2f90cb93dce03b807b0c36099c16f4f3780ee01ec1898f3384b20b62798c5f11131217642e806699eb01f403b8023002e33d422f470f8d6a1c3a796c88701fe2132795c07d00f214ac28f4f1f8a5e3c7a794c76709713c9e30986de9e4714dc2314f058a4a3c1278fc6151e31334612e82d88ee33c7c429837f117e222c3b88cd110713be603b807b06363bc2668c37519a11dc677f8ef91152090479180f3068e21b4195833f0ee2204c863837d10553c8e03b807b00f206d40dd83c71e431b7416e4eff80ee01e477f4f1f86ea0e2c4364f1d8a5a13fc7294f1b8c6e1cfc3d64f1980fa01dc2314f178b121682782c07d00f2153428f4eed80f63bb4782819d03423f22782ceed00ee01ec7b0819b1f0d3c0e05c80b700fa1b441da80109dff14c410881b89df713bc43bc49b0975211603e80790a4e3bea417c84510ee20a407f882e90ef03e407b8876908b209c41a80fd10891f9e03b801f002e01e43f381b49df7127c2904ef980ee01ec03c82d905be0f1c77bc6dd03713bc630b82dc9ddb01dc03d80791ef6406c0d18fba9dcf1b74768c07b00ee3b42771c07d00f23b5e252855d0a453b4618982dc9d93096416f4cc580ee01e4608ccc518223f340d08f88998b331480e4ec78aa615f2709c07d00f236ce25285209b0b01dc03c8531041606e2668c38d10d933167df81a31efd30460cd819d1ec92bae0d08f8c9263013c04e423d8282127489a84ca847708ec11e8698920301cc3d6485b887e4b042948e9e90ab01d4238878e909f074c8d5481b844e091a0aac155027120162b585449007077c0c848018d521b9a3f8c0cf03b2030a3f5c52f08a61b7a3f4c0cf03b6030a3d4c5ef0bd633623c4c38719251dbe2f285e90bc233423a6c81b100d1ce62f585a50e6f42ec36246f78a6213fc33cc49d1c25168e2c485a28897112c2248f668c6b386430645bf8cba1c2c407453f95d60e145c84433870a24c220ccf6b02aa3d5a1a8c47f0dd900de26c83df0dda1744207401587860d2c3458015006d0d3e32c81838c121fa20b7c50d08610376028812681af175c141403783b20eac3f880b3044100563458697078607641a5817502f205bc0b484e708fa3b8c44683510262005403f80d7221603740c18f311e123cac79b80370c12112c77682f105ce3ca4796822b057e20140434183829205d40bc816f02d21a5c34584e71dc60d2c0ec83c3111a0d4400a807f01ae442c06e818303b20d2c1e1888d069e1d34788434f8e9a072406c806f1e2e11cc76a42a984560aa20c1c1d908fa04c47918f071e4e3c7c78c8037034211cc304844b010a1c7c90387850866004c15640dd8d161a5c0bc8169069607641e184e7111a11f4771813102de0d4400a807f01ae442c29c8149005e060c1a780dd083216fc225853f00c516fe017900d1f5e405c0d0841f0f520b0c6d9453f8e3a1d0438a91ff005e02140cc81a1043e3b1c7da8569083e11bc2484419805e40247d49007083e06842258d8481bb00bc34586970696139c446910b01ba40248059007083e11bc32c844b00ca14fc24940dd86961a5c34584e7111a11f4194839101ba0bc41d540dd857e00bc20c8fb501ba3e9a20cc02f0342040477343d190aa0e14427434f8d161a5c0bc816903b20f0c273888d08fa04c40b7835100fe035c88581491fe23fcc7f6860907560bc41738feb0ede3fba0c1c015005e0764345869702f205a4273847d1dc604c41a583c306a222340b78149198a060c225846b1dda0b9c03187150e361c748ff87070e8202140cc821f0ad2124420f8803206d060e662802f03b20f0c446847d02620d4403f80d72216410c820841f00ca1c6c38e87070e820eac1738ed120690406934808281af076408040158d160d2c0ec83c31dc6005406b80d902921fc410f8199030509ce3048634826301ec17680c2802b035c1e1869702f21a2c0b484e71dc605bc0ba80148203152410f852b0375005602d834b03b20d4444681490d161a0c194869107560eb43f882f105ce0bb42ae821f0332447c33c85bf0dbe1ce40988273020240ac8118fbd206e40cc81a807304560354018801484e7016c7848f311e563ccc7948f2f01aa01d4115803f002b12dc1e680148263115c886410180b604047e08fc51f8e3eec7e18fb9006a10641e68073045601943898e0b02621bda080c0d5006209cc480871510b60d3c8168101096e40c21a7c0d504e62404389803100b601cc1158c11069e1bdc82183cd207d09ce0189029204a106425b827300c90d3e039803101aa))) (q (ReplayFast.packedGroup 6 0x4aee4e3838916154ae618b866aa56b0f6c23b843ea567097416d52b190d64aae1c68836a54f496458052a58da21adc34c51e9816602d48f452a383e207b44cc52a186260a8c1be806ca49b17ac2f78b26a4974934925529f8bd617bc5114b0d961a282a94ed29d198e13f44cc529d89ee13ec4bb47c98ae61f243614e3fa53a2bca3f2c53307ee38fa3c9c7e50f263ea294ec38517894a6e0128027056e0304960529984223f1a94bc0bd017e47a2949c1df07614a36013801d024d4a2e24d8097251313b471d86c8a40b481457b5287870a2f32942c69d21854a0e1c28bcaa4f7009489b5279870a325a93bc385192949d627686c3101238ec3e886730b4249b612091fca4d7129c0155267870a31a2932c0fd225d497e18b82e0a4bb1aac1c986e6a4b707f4061525787c24b0271dc5371012110c71d525387c646ca2b6c52f0ad949463b387d6a3d30adc01492c0a3071a948c18f78962727441c48b12904347a4410524f89da13c46644fb18bca3ec233bc677097549361c683851425492e4ea8389162d48f691e91f6a48f0e3451d524590121b127bdcf7b093613b43d7524390121b228f9cff52581285650a91f2a3bb18048ee52418d5218a43725237a46e34a291fcc9f0c52326291ec38d070a284291bc6291a4128561c6838514293366312862f19b1348e312862f1a45247607f80fd123948ce312862f16c93dee24d8f7aa45b12a434c522b8722439a914ce6f1011489e02a840285330a643355219871a276a90ac0f9225d484e23d86668e1b1c3425f5211870a2f5a907c4ed097d256e07e895aa41b0c641705205870a2f22901c0bd0441349e3118d268e9b1d343635201a3862c028fec31305c1335e66b8cdea3f742bc8f251f98bee16ca89fc625227d47de4e983891629208e3b188230dcd47ce4eb8389163147be1fc91eb84d216da8f4c80b10c5479e351833d217947963148800a3c7075406151e187f2119a8efc5ff0b653b1602d8ec4a3bb09742dc4e8b9d1616828edc4eb09da334a8ecc8090d8546fe8e091be961b07bc4b44a0596220e244e749c993920e341c28a04939327241c48b0ca3ab02cc05882b7004a06428e9c6af0de1473e0f88ca4a39b2bec8e5c38d13e5471e57b91c5871a27ba777ceef1cb715ac2b88e5aa3870e344fc51c1870a0e344f44aef8d461a9c57751bf95e246e61c489c09ddf39642b78eeea36f13ac2768b289f8f14c47e3403789ba00da0fbc1c703ed368e0e58da2a36b11ec42d4fb98bc23ee2427c05d109d20162368804847b140c11e40878072021a3b5c6250ed533d62978cf49f5f1a7c7d7481b8066206a3d4c5e10f511fc617387f08f67074c3d943cd88d60f328d9c5371cc146be2ef8eaa81af0bcc06b488d872644823cbc1e7111900260048796a35b01c4369807523b9469e3698195004e45cc05f92c103be004228bc1e10a2d468e2fc840ea33f3a6c21f849f07aa13428cec48105de030a8ccc39124a9465e1c28894a32b0e2c42848f186260f22430c8f110c1215e1c5885691e3186c478519384223e9a8c8c31324a921961c58864a31b0e847fc518b8d6e1bba8c3c0df0032009c20190410801460e70c86c6a303054494a514da29a01928bfc55d1d3d168e1f585a2a2ef0e341c78a78a04303fc49b84f112853e0e487890d09e2246a575cf8315d640828b8c52d099935562f685e70be2355266eccd719ba188c6704cd78c52189466b516f964232dc07f8a1ca2db177c66dc5ed0bd6336a3b7ccd30ede333a080c02f0201145e07785169bd703146f55165893e14728b1c1e10255458634c83d722bb165401543cd879a1124218515b8b923fea392c2350e490406080806287db0104209859d07d94566073921ea1c314c48704649845a0a0a323c647018219228a9c7310ec13ee635285871f721b128a8c5370379453e29984d0a297069c04d51498c321a748a2c52f2205450e24d84b8a2771a1436f47118e221b92894c34b10493e0e0d1819b1f05449e78e83fea22b070c06ac0d502691f7e0e8813481070b1c11387df01060edc391875d242e206c138833906960e0a041c2c701050aae0e182aaa22716c4883c69309a144168608508a1fb14e42bf47a1869a1e82043c2c7010d1fee1e187fa8e13203c36444958e12125287ac22704e143ce31483931001000e3c78ed50e26000c03150ef890e0042875d2210a8508f635f823ca1cf1d3443147778e621dda870c6170dbd437635786ce807b00f431550d78d3a434e30c90c2a19f14cc6cb50c18a6642fe24e84d0a08b16342d94311858e0c42821c6a1218541062998e52a07f00bc8cf5037826a002c3c74e5d893a14cc72e50358d461b92819c34d1d89398630e8e60a063089c3e5502f82e6131c284502d9d021b22815c1c9232940a629386dea04f185421f50258c2616c2811c5870b3d40762948e4ca037186c881501781fa12fa806d15124e1402e95783008fb71f6c13b5009898a1b7a803c37b024d2e1630a8b84a00b14ac36f500381da038c0db5001844e0a9a7ffc53509952ae655c87a69ffb43dc2074ffb88fe103a7fcc6b90ddd145e28b91368fa707243e94ff780b607443d64ff5894e0f8434c4ff38a3244327f8c053080104ee0e7813a9fdf14a421c855a9fdb08ac3e54e338d4a1a9c6c487f30aa60bd47f68fef1862) (q (ReplayFast.packedGroup 6 0x4b0c008540985ea1942a03c47d081d062e0c581b703ae03c2a02c1e70ace03041d85403a6b61482a00c18d0a39484e9098e9aa7ff1af49f28698a7a34f445eb53fd87a63ff29fdc3d327dd4fe627b8bdca7ef02cc05883b0a7eb1afc91653f38b661a542c785910692042401553f1956213b455753ef865e0cc4015533f87e64cfa9f2c33327c92ace5598ac909d62b129f6c0bf081d4fae05980b50ca14fa625293c4a7cf15542bf53e5866a00aa9e3c665226344c4008497592ea25cc27d8cb492eb13d4276897493871a8c4e147118d461c429a3c05d000512e633784b8a67f04749f15323a78e4c8a405d347267e202c68c53e39efa0d24197802aa7c330e43178c32a7bf1afc25483350d314f7629a90a90056042c26652e1a5c2129c20753db812e3c8a9ecc4ed16e931c68db8c5318e213ac64551b7a36e4f5e27884ed18914f561058580a7a70cdc34c53d187262e0a9e7c0e301ca1a629e6c0b5017e08829e5c535099a05e40de525b840e496a9e4c1d907614f1e0ed81b69bbf14dc6ef53c58a56146a9e1cbc509122f1a9e0c22103694efe04581b8a77b0804061808b1f8d20864109034a77714c436f4437a1ca088c21b90f0a77324e44c7c4fd163924964c784f109ea24924c7caaf09fa249a4bcc98f09e213d44bc498f997613f44c753a3803e4e8a9dbc6bb0bb51e0e2c4878297871a8c3538bc2a76b17842f58b64a7670a942128610a763181415153af816602c41d953ad8b12182a9d5c5e31ad54ea65de86c2a6671a9c39b4aa7a6662a9a9d3c6250b7e3e229cdc3eb27354e962a98fb4a747005c0939328a743180c367539f95be09145b5539d84161fea9cdc3e919614e661f583e9195538d62988e350dd94e5e29a84cca72b1aec34c915d8b26457224cc3e309314e4e1f784d0a70f18949c353918c421bb23a6c6a30e991c2638485a0a71f093c12f802aa71b185423345a387d64b242d14ae9870a2ba29c5cacf070e32529c4c5ef18914e1e2f587f68f0b18e4331471f8f0a1c7a384c7570e113a2e12f83488fef3a2c3fb87d10fc63c5c16093768f271e4c9bb5383a7061b22720c6a71c814e163619383a1763c5a9c0c61f0dbd2a0e1c38a82a6ff0fac1f48caea4a349442d1483b90761f3a9bec09322a14dee2808e52978301445e04e8b8b12197415e82c51d164dda999c38526652a9e5538b14a6f30e145b1482390464dde2c4860ca60f48cc3118b68954f0e2c5544a7194e24c1a53acaa7070a29d2553caa716214c1e9838b0894e30e145384b0b81e612fa551caa307162c2a794c3eb1e5142ce0db81b90096049a4e1d0b30d8d202e27c8cbe8f77188429c89c28f731ee43dd880b0ec61b14336860ca6eb0bbc8c55373894e4a929b8c4791d354dbe13085b4a6db189498c536b884a0f8c22e5369870e2ac29b3c11904d60d229a8d35126cb013c0dd53638c4a49729b0c4291ef14d7e17d865c9c4705e47114cc9891633229aec6250d561b929adc479087d4d662c685b4a6af184c95e53558c2616e29a9c3e522854d460db81bb018e02723eac1410fa94d3e00d802907fd4d3602482a2a69717fc13185b8a6930fc42db5347a6864cfa58cc4ed09e213d44ba46358c6a1b12555caab1631478629b8619012647829a2c58b0c5e18329a1c4ef09e633329a0c625216946de9a08c66963f2c7c5948b5909d62d1258fcb1f236e13dc58e4b1f963e13c459e534189ee311299fc99b267b25f42758992977b1a8c35386a517794cee2c882510b6d4ce627b8936a66f12342478b1aa66b162c311860ca62f14d498b533394ee0e1c58a533185220f22997c1d9036d4cb62f88b22a65702bc05b82210fcd4ca603c807703754c9e2c8823ea64b08840dc5323836e06ec06382209e4f1a74793532187aa10fa98fc62520691dae214876a99bf12342448cdea5e30444978531d8d7a0a042c685f70bb54c6e2c8858d1ff9126624c84caa63316fc4315317893a1404265451382fe144a98ac3d521a14c4e40990aca62318843324b1996322c5a987c6bd261b165434c530b992a0e2452b530983561342983c38b1541444e08891129b2f13a46cb53059d021b1a981d17713a94c0685d86c2a5ff164412885b2a5fb184c2c685f50b614bee35d8698a5f311ec33452f78a4e127c97ac05500a2134295fc613257d4bce30a92dea25b17e43344e1f8c2e387a39bc7371f513ca67d489b59e521f5a4d7c9af070a0e344da4a6f8a6e44b24d7ca6f135d4bc610481bc95570e145554e4186561ffc72052ef87d639ba555c38b15552c661c38a78955b2c641c2838b15592c6653d838716314bb61c28c8aa5d703e44a252e98a5e15ea964d2c90fad1ab619586ad0e014b9e191866a9c8f16e42d983f91c8d49ce939866aa5cb17fc335527fa4fe19aa971c0fd1219273e1c289ce954f0e2c5534a71870e29c253ac38714e94b8635f814109cd4b7e190866691c30c8c4704fab8bde3eaa4e1c6af0dd926d61c589b4935f26bc1c389c2a5bb188433352db871626f296cc5ff0cc54b5e3ae824694df0e245374aa5870a0e2c55252d58d121472537c38f14dd4b461ff85b6a59f013404d52cd85f20b6a965c317256527361c289cc961f0e3458752c98ece12fa963cb45071a28f2962cdeb05c14afe1f083d50bfe16c2506c38514194af62c685f50b65) (ReplayFast.packedGroup 6 0x10a441d54959f5613c498054939e3a14b427f949180a6132a009c6250c19001e1638013000e4ade3b092170e621de495b548f8c3216e2a46c53509a13f4636d81b69f8b191c32584810de138b617782b69b834c943784dbd87ce167a0d0c1a11c5a068c6de41a18342066c6e048f59ed63f140ce8fd090d323d44348245110d522e0198064a9130bd432654878d3e3a9aa42c0250241520e0118400830b03640c252afa55e0bf2a40c19128fb0064a3e4fa39f460544784547f84520aec0c4547d804e10026f3c029004e0cdc1eb41338386379c099547b8b764002884c045221151e602281268e97032c11045f38b7a40043b4874b0be551de1ea935aa3f316348fc435380b601741a954758c2e0b6aa39c5250a9a1472a38c52722fd29ce1c68a72a017402c0334ac988d6124a372c6a50c5e1b92494d471125213b449344ef958a2b24277892ca8e313ec27a8ac0a8df189439b8449275951b685484caa8d7074ca34c46d22ad4dde2c487570ec64ddc2d0541b8c4a506c1e482f92631519e18d83c8a03b1b4c80e546580aa4be2a31c55d27d151861c28b1ea8bf1f4422185a5067a12f2a2ec1d50321291e02c8a46a8b7173c864545980f60bac06151658a4e4592a2bc26d054551561b383910e9944ae16291569d0313dc740912aa60b13b498254538e163dd2a28c7d10fc63aac9bbd37704820a9416d544f81360b82a26c61b220e16daa25c23b056d0eee11383bb21e944560a59114a88b1acca224e7d8bf239f26efc0971bbd3c9e3688f26a3df18748f751dd8c364772727c6191c9d46e61c291b8a8531494a1454338c3650ca74ac5271d29472602e900ca0670174819502180b64722230c0f92041117e23086dd08bd51263b2871900c60014153502b80e240aa023c04722450c2618c8309018549fe292927ea88f014c8888122a88b141436754438bf61b3aa1ec6b50c8a1bbaa0ec5071d8d501602983fea7eb15642bf49e5871227929e5c2172649477e30991de9c6318fc71853c18872146a9a5c2e90fd14c961d283a3018549fe2a6857e9f7f14b47df524fa4fe198a68bd24f197613dc68b51218a764482906c08b241944ce02780530369444e05980b50c9908fe05e80bf0c99036e30985ff01b609842d986950b1e4d9c1a481092635080603c80772649036e30985ff047e14dc06d8f1f0cd60c8c939866308fe08049f380c281b708fc1fc85370c2617fc97f80db07ea4af42d8869309a2042c0158df980ee01f423240db847e14dc30980db25fa37e27d6c07900fa14826fcce9108b9036e06d823f278a0fe430985ff25fe0fc47d6858d0d0e1a4c6fc850907060ebe0a183ae9f5b036c889823f0c2617fc97f83f9278a0fc46fc801f0d3a3eb41c151138c2617fc97f823f07f24f1406d83f11bf2142434e91130d7644cc254801f2216139ca0280110d324f941c15285850a0d9a889c6130bfe4bfc11f83f9278a036c1f88df90a12444c899c1430705444e00f869d07064f9489993f49bf300aca16813d80f201dc05780b72781036e11f85370bfe184c06d83f52225036e11f83f90a6e184c2ff92ff1bf216c4349868d0d2a163c942813d005643dc03c807d016e036c79552859bf208fc29b86132216117209ec103031e04f26fcc23f1bf21a3430992849bf308fc30985371e3237e295fc50d114d39f6187863d0cd137e611f83f90c2617fc97f83f10056040c29b92bf095a063c6fc8e7d03754afe11f86130bfe16cc9e2869d257e0dc429b83ad00221b7a95fc5ff05224afa1fcc61307f24d2a9e2c5ff0f17184c3c5423f8c2617fc95c823ea5cb031404e52bd8b1e0fcc2d8519b8a564f1246bc5b90b66163c1ff423f8c2617fc11f866a906320c427b84fb105920c641884fd11ad08fe309823f05224af2498d19b002108fe30985ff047e0a442dc423f9262507497283f3081e0fec1f9830f064202ec05f93e5076208fc1f983fb01764f9487b86bf02864f0e1448366847f16441288279047d24c61488930919b23342f488c492630c8c19092e50bfe184c2dc85b312621a4c1c1811127954b9630992e50c2650f42ff83210b621a3434e93bb278551061088deea87f126c25e54238c264b929e2d3c50a42156c0f080c2a7874f0c1c394229d0b1a7474285b2a87b50f41318c3aa87b184c2ff92bd0b66163c7fd92d98c264b62a1dcb1f28730e14638533f87f64cfaa1bc49f094644daa1ac5352652044499554338b2209542d952038166480aa18c1d5226d50be0de81b901c20372a16c053024d50ae26e8da6a09f1644827413d827a03c29e1d3c317994fae9f5866686170b7c170830b056d50460de81b902125042a14c5491d3d48be9178542a84f484c008542589421342a11c38514d948b635d922ca82301e401553f783b24fdc110504f8c26413a93dd27b05614c9605780b726494be603e9410a57f4afc97c92c09f5b1b4c7d65421872629f27d6d3e51f59507e2a1922f0021507617182b29f5b12947d6541b872242d2a0cc22f0569505e0ee80e7028d50560ef9136a82706e40de8079231e03849118053002250461ea802aa7f34fe45f084f118014fe627693f8a5a343442c783d50b6d413e00d802925a140ee18d82e08e5b413c7a48fe30e5a40eaa07c31b05b60f24a06c2ed056d463e01480250da644dc8c780bf2817)))) (q (q (ReplayFast.packedGroup 6 0x49a67ae859d1ecd239e47188e70bda2352922c36d0ee147ae45688bb0bda22628f3c4a50a45391e30c8e46a3b700a40138336a2df18642d8510785020c5c30b85f905460dc47bfc6fd05c139ae29983f5220e393a72dc6d10d6a4c3272ad3011f5137862f794949a33119c23183e3084a3dfa663c20902223b0265ac4390a96146a592c61b1cd52abe30d83fb23d5286e16f80c90135263e12c82da8ffb157446747dd87d63ea225bd269051512ce065923080cb10540324461a76a2d742f28b5e8777158c1a8414f87861e5a035d2350bb500fe3e885a4800f1a7401f806b000e053c07e83bb09e225dc003803f00d6053c07e83bb09e212cc274869f12ea11844bf44b3800e331c01f806b096e12cc0a780fd07761a8ca2f924487771a6c34f933d0d3613a44cd814f0d361b6c2c18211070a25b20a7d4c10d4203d627884f5126d001e01f869b0d3e1a840038939131e2d12003c007007e1a6c34f80f5132613dc4b940f58d36001c34f84f909f632fa003c0070d3e00fc34d8d19131213f44ba400780d600fc27480f308c2001c34f838b124e03d4a2080fb870a259207ac69f12e61a744c586fd012e26041fe83e7083e3672003c69b0d3e302407d80f502b2053c035803f198e03cc34f84fd19821a8c43188070f0e0eeca2080071caa31121ddc69f0d3a32dc1c58aaf0dfa025c6d683fd052e36746c5859b23cd001e36d81bd0fba36b46bb828f052e0a740378d8f1b16365402e83bb000e43d23eec29b052a0a841468e270e2b3b0c73f8ddd0fba3a62230c6db1b350356108857c80d700fc34f869b00d6035423080ff1f05118606a86a10d36118448240d58d361a8427a80fd01f22752035c03f0d3e1a84a5d806b071a4ee2035d4bb0d3e243c27e8a18807f0df401f40659dba0154796403f807e01ac796803f198e019415084111db9019601f8cc700ca0a8476e40658d3e1a8438a403f998e1a7c350916f01aa107c3fe814922de2c9401f80d5083e019438991b10d3a1a6c34f86a10c0a0a3c14b87150b763a3c8008e748ffb3b7438ac4b723b5035634f869d07fa111c274803f01e61b6c34d86d90d423cb400d8017009e01542318e9101aa05f42c181bd09ca2c7c72d841f196a03fc50d40d586e2052466384e90cf61a040b484e7083e019438987150e3a46ec8d891ff0e821ff47078e7f01aa172414e80ab1d060e6c73647fd9bc20a242e780d70ffa3b0a6f0c67f0cf6378415184810bb537862dd85c9053a1ff48008e888ffb021c3fe8de0a3b72c741c28c44a2df45bc6ce84b7164a331c6d6829d08221a7434d8dad0c0a17246d88d950d3e196465e516fa2de362c592869d0d36331c6d686050b761a7c1fe8447051e0a746c78d95044e0a9c3b091ff010e35dc0278814a2df331c14b8dac807f1a7434f802d006200fc40a8d9c96b34bb45ac4d2d8d3a1a6c3508b6101fe295a665c22f28c92c961be8ccb198e476c27486db0cf61a04696916f2872030c59284e702d215f2a1cc6db0406468e2aa857ca2df1b6c2a8857a9a5b1a7434f80170046468c2018edd096e228a592cccb0a7250e46c48cc709d21a6c35094b10c4234b4925869f0d4253144e4869d0d3e1a8425b84f101fe45bc59594971649531635094c509e238faa62c69f104228faa58c30f0db2199aa1cc37109d2332ca58943901720eaaa58c6db0406079c2be54399996476c1d68e310fe549ce2b18d92a347008c05d91a2a3b713a466586db2961352e350869b0d3e2c7c34e8ab3048a34748ed8d4a99971a8434d869f163e0df4a1c4cc7998e332c34f93f8998f107466384e90bba226436d86d90af649cc2c1866b0aa21fa2a61c4f1298d332e66385dd083a332a926c04910293cb634e869f1029332e79680f30d361a7c3508cbf165203fc07e8a2512fa332c36c92e699971b64665847f0cc5332e36c8ccb24e6530a665c4e90cf61b6434084e7027e49cc0614cc7998e332c92654c3a4b6030c0f08fd0a49b1a6c5f54d2d8db65322665ccc71996530c27486db0d3a1a6c35084eb1a5a2d846a580ff2992295a696cccb0db61a6c35085ed16d6353c07f94c914d1332e34e869b0d3e34b2663c69d0d3e331ca6285ef0be2346a663d4c309d21b6c34e869f0d4213c42768ccb198e53248b74ccb8db61a8492685eb01fe288c66594c98416160aa61c69d2986532427884f512f617ac4bb54c98d3a1a7ca6294c789fa17bc4c554c58d3a1a7c65b85eb1979530e34e869b0d3e530ca628d2d9a3a34b42f68cbea98b03f4a6054c38d3a1a6c4d189ab0bda25f2a60c69b0d42250c2798b28a97f19ec34081db03ae139aa5ec5e5134152ee34d869f0d422d144c980f7147952e651e80fd13a952de07986db0d3e1a84994882e9a4b347469685df1a4952d632086649e5b03cc36d869b0d3e1a849948f2d11d552ce2408662a963084c2c154af8d7a0d9a31ac58b0c46179431a54ad88923de2966c2a5259952ae17c93769b571a7c6d554a9a79e00aaa53d1630a35529611d82b0a94739bc8ec4c1980363062a50c61b05c1527e12e861b0b65527629983f50995526e31c85f52697184c331448189024d2aa36c6b70aca1bc2957d2af24e140a634f86d3205140d629d9034a5cb14d4a36404380864b92a4cd40b07aa0042725c49d1c95525e35187369077126c2c483eb0b3e) (q (ReplayFast.packedGroup 6 0x3d8447d87690e820e6c223843e92eb074c0e58f6d0a323d6248ac477122a3d640e481cd123b23cc7ab49158a323db40e881c71eae3d6c07388030166068c92d9158921f0004006885c91f301d423592d291eb3d5c20c9294853f06fc47a8f5b053e05a40738f5903963d941e18ee10ff523d60e388f389ca3db23f7c46f081e139426f85bb1eda3dac37181d30c6e201439d87ee91cf022c0de480b901623764ba8b1909fa13dc4c448db921e2444276891a919b3aec5ec48c589ea13ec68a48c3a686302245dc617062e263a458c867070e2bc2453cbcf07262dea44fcbd107262df244bc4dd09ae1a62445ca8928422a7a442c4e109c608da440c935071a242a43dd3d1188113be49484ee90f320bc4ca4875828a21ce35f84e690db14aca004867870a0e2c544485f92a20e144994859889e11247b4485395722112425ce79000e37b2424c5571b25211e027869d0d3e3a1a422c449159120f643782de8e531ca42494839809e3cb2101c2030b0120d648a8a3901fa2742417c91d25d6275a3d7c49b0f5e143a416c39316e11e8e359882c8b470e244f544bb870e0e244db41a3897620d42d18839034620bc42c41a38f4617a40d184bb106a168c41c85dd108a20f41c3885e908b18e49a541a383460de441a84bb0f461b0406d88390b4626ba41fc49d25f520f646687a290731dc425d8ef906d20f4241ac7a3115a17bc41a8859071620e43d188ad0bde23144238872907320d41c388529057047441548359fd212ea417c387118920ae29a93288b470c5c66841a3834612ee3d18f31117509b630c886683eb126c07c84ba834707d40d1883110a5068e0fa81a306ea0e1c46841a38346005c13680770042008c0fa94110a6e01e40da811d105e03cc3d18835002e008c202807d00f6228c41588a7113e22b427a83eb0b4610a483b8241058222c442948358346005c13680770042008c0fa94110a6e14c403c81b5023a20bc07987a31ee6228c41588a71152227c429849b1df610a43d587671ef61ed440883871186143c86388970a723e9444541f584da1f9c0d1c1f510da09b40d18847106a20e41b5882f017202dc1d58cc526023b8c4614835908e225a0d1c1a3107a20e2418c07700f6185c764482980ee01ec76441a3905207d4136801f002e048443c883510ea220421481a2905307d413687a30d8201dc00f801700f23c7c30a8831105220d4090887b09f620cc41f887d10ce142241fc1f50f4617bc439483d87120e3c44b8f3710a520c644c87a31e3e20c413686c10bd217bc45686151e3e01dc00f801700f2219c091850910661994424483395d623d2332c26126ad07d61c68664834701f403b807903ea20fc80f81a31f011f8603b80790fc11996332826d00ee01e441e81b5106520f619c826d003e005c4224833870a0e2c41e8ef9106520fe03e807700f207d47e146658f4619942f8884b071a20fa433c53307ea37e2425c33904da1f9a422c7e7024119961368339071a1f9c425426d8f461774422826d0cca221446d88dd0bd223e42c6949f0716219a46dc26d110a1e8c47985ef11b923662989102910b211413686650f4617742f585f10bca236446d858d293e0e2c42c46658f4622142f8887287a30f44436426d908a21b405b80af04da088477c83d18716214a136d245108a09b4332886f07a222c603b807b1af121be00b8021104d09b63328845002e00844378ef104d921be922884500ee01ec16c83d187a20e2c1c3886e8ccb211400f80170bba22c410881210ee2239c19086131e3e02ec05c8023002e1994328912725f9239e309869d0da2432c7d248b1816e02bc10c86130a621a7488186130d3a02dc05782190a6202ec05c80230762502c36f4845908a211c05b80af04420864298932901e604743d18897114620ac45388e7118644bc35288b10fe60e1c31c88531ee647aa473c8a310563a8c453484786d21dc2422c0b7015e211403c9429043521162958e12905f211403b8023003e005c0108123024e14aca0847a38f4622fa413c31704d91e8e00b80230042007c7fe93b5015e209c00b80b706fe17741c0822100ee01e40da801f0f461404803482787021ac42ee8827105b1404367482786e6005c057806d06fe4ed42ee8827105a0dec00b8021080e19ac33486170bae515a416c0b7015e087c1bd8017003e048c057806d105e211c21088c510e62374416883f0cb63f2a423c07700f23c247858f011e1a067432d884a904f005c00f8123015e01b41bf80bb004602e405b807d00ee01ec2ee837b105e209c1d990dd006e0a4426c8fb5064e0b7ca4f861d0806239c423842108963c42423c8c5071220fa413d3b506fe005c00f81230bba1ac4057806d06f620bc41380b7028e3c0c10f80230d3601f403b802100f20cdc14887a309ae136434c8523108e3c1c98d8eed080649a44564f0780fa01e47e98fb7257e3f3a776c0b7015e087c03c93b91f4620aa423c07d00ee01e47888f091e163c047838f151e1e11c40ce805b01b2368a413c0b7015e087c03d8eed1f92209c41e81f3108d4ee60ce8838a76b1774a2288bea67b0c5c33250c38c3a430a986c0b9016e0eaa7f4c3171de301dc03d8ef09f47017c7d1814d02ae3fa27d1cfa31f6d4c061c9888a9f9707b407b8fca99a301dc03d8cd0a5db02e405b87710755) (ReplayFast.packedGroup 6 0x1b47ae801d081e16ec3ef9030833f05dc78083011eb615bc236815b1ebe01740df819f1eae078c0ee8f651eb201c490e873313ae07ea0cfc46d02ee3c041808f5b02b63d7c0cf81df1eca0d343f785bb1d223da403a8ec4833f3d64236902a82ef04fc0ad8f5f017e107c20a84211ed63d9c7b790c909b216ec2e484df1eda3dc47ab87271df609dc8158f6503be3d6209fc13f08da3db40bb853d1e0105de09f846d1eda34540ad8f5f027e11b47b681e71eca07947ab834d03b63d6c0f082390ae2054c099c9d7026504fe09f81771eb60f747808cab1eca078c0ef81e71eae3d6411c8f6d1e0e38247b5819f03ed38261ee8f0102f60f74780813f0fbe056c7af81bf01623822783c7df02b63d7c0df80b10292382691890311eb932ae09f83dd1e021f7c0bb8f5b02b63d7c02e81bf243a1ccc3f78f5703ca3db42b789d703f6137c78449d7877a2b223f7c15b1ebe1f7c0df8e088fbf056c7af80711eb207740ef8f5704ee3d921eec1771eb6056c7af83dd00e200040058f5903ba077c7ab8f6502a245346ea43dd827e056c7af81bf25a505de09f815b1ebe06fc0bb81d51e023d6403892d2827f16ec3ef8f0106023d6c0ad8f5f017e02c42078e91003a0f4c1ee8f6908be01b403a844b029204fc7ab90331eca077c0f38f590a463db42868caa8fbf16ec0df80bf081e3a441e98f691ece01d401a8a468fb33da42dd8e908e4f11d423887219ee23da41ed915a8a7b056c7af81bf03ca079c0ed8f571eca46047ad42879d223da20adc1bf02b63d6c18081d503b63c047ac8f6d00e20a3c1428f6f1eba00cc786415b82b63b220c3c6dd0cd5056e0c381511e0e056a0c3cbf1017a0a341428f011eba0a1c38d87070e4e3d9429e8f5703ae3d6c0c381971ec20ae4390453d851a1c9c7858f6d0a7a46ec3f78f5b03aa08e43ef47278a7a46ec0df81e303be3d5c11c81348a7b1c4c76482878a7a3dbc14392711eb914f639380bd252249c42118f5d1ed619242eb8f7109be14f47ab4727850a3d741468f0100660d2c031871323761f641af8f570e4e1fbc4eb8f588fb307640f181df1eb61f647ab4f0d884211b45234f0b83ce076c3f78f5a9e133dac0ad8f01037e0c047ad81531eae0774146829b052a3d647af8f631eba01c402e83bd22553bee77d815b9ed610640ad81d71eb53bee77d8f091eb6075c0ea81d91eae3d647b2853d23523d7a784c1511e0f137c7ab4efb88ea3b847b681e508313bc60ad8eed89be3daa770c47511f313647b6453d8a7a07647ad88f902a23b261468f008a7b0a34780853d00e23d640ea8f5b02a21fba29ecf01037e14f40a88f5b051e0a140ed8f6f1eba3db401984750842291a29ecf010fde3d6c0ea81db1eb23db423a853c97e30a247b148f983ce3db423a81df20563d623f7c2890fdd1f663ec8f588fdf02f47b18f011eca0ef41428f5d255e0ae415d87211ec117ce32b83048a7b01c40df848389064ab227cc46908fa11dc31b8f6d1ed2108447c853d092d120e0198d788143033c0504301851a05de24181771ebe0a847b781a3019611fc27c8f6104560c0406180a103b207547ab8f651eb20d344db80a70b761b84328430182ee3d7c1508f6f05d23d8c32d829504563d9c7ae926900820aec18084b38eee092a0bbc177090705d4024848282ef0a847b78f5f1ee23d9c3f781771ed6105c14a85f282ef3dc43f78f6705423dbc7af8177082617ca0bbc17709651fbe1508f6f0cae2b222f9cf5d24d217ca13ac27502711f6e6d3840e8e87106c319c40f07a63d9a27cc47f019601ec7c582ef1eca030c05081d51eae3d641a687d30e8645d487a8cd087373dc432c846f0b76030427c8f5700b6073c13b8f5f05d63d84480873f0c6618dc30486e31ed23db488584d9073509de0e7805b069a14648d586ff242e003c13b4519801600343ed44f988161fba1cdc40b07363dc42728f5726b616ec28c8f5917e23d8c7b58073088e13e25f8c2e505ce3d7c7b2822b069a26da27cc1c900b61964397849509f240aa4dbc27722fa1f4a397c65917e10e6e2378f7082ab3d5c0e88f6d03923d6405585bb04563dac0aa8f6505ce3d8c17a8f710d76030405c8db71b6a102c4db8f690c12459c7ae8233005603b487d8f6f0e5e0e6c2118f0082ab02cc0e7834d04ee1d9487f813902aa05240368f009d7716ec7b5804900aa3c047ae8419083e522c38991b11d763d8417590011ebd3aee7ae85bb1d7609fc7af43659eae0d947b24ebb84520a9a751c46d11e53a1e6db8db508da22147b6479787821e5a6fcc1471ead207615d881d255d189e23686269b27056c9484d79850a3d720fcc47d03ce04c40fc8f690a3247a20fcc47d03ce04c40fc8d1589b23daa0fcc05b02a607e40cc91d499a30a547ae4c0d8f4e1e948e8903697b303340614b1985423dba575c00f04e12b2614d8f629573196c24b430185760c024ebc1d51eb527460398fec93133d844128f588e5f25d432b85bd13123d640e4872e931326247b088fb0ed21d3c31986091ed226de28c910a931311f40f3813101963d6c0e1872f89ca3d5a1cdc5bd11f61da43a7872f0c120e6c7b4472f88de1cba4bac6570b7a2454039800d1ec2303417682b90565245602e87cb22aa089411582b9055e3d821cdc5bd015606fc23b83db221625d47b289150262))) (q (ReplayFast.packedGroup 6 0x3d8c32d847f08ee3dc47b48139045a08d47ae81831ec104e623b8f6908fa3db423f8f7101420a0c0ad8ec9084204e20adc1d103a60d9209cc05900ea11a43978a47089600b41e990f681cf0a2426c8f6b083e11f402c81331b6e36d427288851eae1064948871315ba46ec0ad80e71eb201e409c80c282b70bc417582f31eca3d847b881cf00e6061a09cc47309d202840998f630272052416684188273028423a8f6502723d5c1af839902b607147ad41398e2611d47b291bb039e056c1a5813882b702cc0ad8e87050511d605982851eba04cc1ad90a7103a3d82239cdc31af10fb627480a10292487c20c4005814204cc56e9217252200140a484190696051a1eec3d31572125c7b7865922b63dc21cacf6f0b923dc2143cf67006a107c13b8853050d0a7e7ab81cf11e909ce2e4864a83f701c40cc88031eb107de1e9915a826f0a747b740a7814204cc0a384e506963db437187b3014e142c09b415b80b2429c3248f611eba01cc8064137a26e3d6206bc13328b23d8438d87070e261e3402c81a3018648d417982f11ec63dc47b2865708e6382c2f9839504e5034e94a8f5e814302847ab805b1b6e36d409b81fb0b76035c0698f5f0bae173c7b88f6f02b63d6403881c90f5a1c1c39f81f71eca0a247b186570be60e4c31b41f781423d5c02d80d71b6a36dc0fd80d31ebe056c7ac81c900e2173c7b785d71ee209fc2dd8137069604cc32a83b50dc23c6a0adc0ed01de07e2069c15b1e0207ec2dd8137069602847ab80271b6e36d41a680d31eca07440e181c9025e3db47ad8f5908fa0f0c07680ef104a3d8447d91b10e264a4487d84d903ee3dba069c0a11eae04dc1a68f6502b63c040fd85bb01a60a7c1e18f5b02a2223ca24429f83f6035c2dd80a11eae04dc1a68f65053e0d2c09983aa853f0bb44e88f6082b704dc0508f57053e04fc0fd80d701423d5c1808f5b038616ec6db8db505360a541508f631eba3dbc818897500e23dc47ac85d50ba2447206bc15b01ad0a7e7b2834d027f0a347af40d781ae3c0409f846d1ed9056e06b8f0106023d6c0fd85bb01423d5c0a98f6b051a0a547af813582b63d7206bc137069602847ab8025026604d420c81511dc23d6c7b880d71ebe0d347b282f51dd504d614f80ab03f616ec0508f5701a64a4409a90ff28923d7c2eb85cf1ee23dbc77081f6853f034c05580a1140e3d5a0fdc02703f6103a13bc6530cb2193c7b84275806a214c2498f69088e3fca0fdc137069602847ab80d30032009406080b508d211f423b82831eda3da47af81d100ea0d347b28ed5029201b43fd8f0102a23d6a09bc0a11eae034c09b846908fa11dc7b68f6903a201d437f413781423d5c0fd8f6d09b23dac11c81371e0108e6180813f02a63d6a09bc1fb1eda13647b580a1026e43fc20c841f0e324a420fdc027081e16ec25480a11eae034c6db8db503a211b437f80710a323d647af80ed03f10736a2d8f6e800b019c0028270826f02847ab80d309b2106409b40eb921e1c5a073c28306961f4a056c34d04e10286069802701ce3d6403880a1015a03ac7b882f31ebe01742728f6d236a46147b440eb81d63d7c05080c1004e09fc20740eb815a028406080e71eb201c401384e51eda11d40758f01249240c466840eb815a039c7ac80710142030407580e9004e36dc6da81cd21f63dbc26f81f788463daa0e6d2d3148e16ec0e5c0350c6502b607380ad1eb102860738f59014202b60e688f28143007c05682391eb607dc7b880a11ec6196423781cb1eca07ec7af80e71eb201c413a8914847307dc7b8823901ce3d640e0827503f63d7c01289d104ed09d60568027249107de09981cb1eca07dc0a183b483ef02b40e58f6503f63d7c02e80e71eb201c407580270dc21bac7b681cd06ba3da4238850d243a1cec2a340ad83f63d7c0fb8f610456039c7ac80d308fa11dc23f8f6d1ed23dc40e6850d0c1202b20e5c02704ea039c7ac8071039607ec7af805d053e1eb43b980d3004a0adc7b0822b1b460e3c931435da58210fc294851c853f13947b68471236a3da213bc2b71ec109d67b880e71eb2072c0fd8f5f00ba01c411c921d0e76039c7ac81cb09ca137c7b68f6b0dc6201211cc0e901ce11d48878f6c83f70d7c07580e9004a36dc6da828303f3174c2ec869883ef009415b41e585123d7a0dfc1d3053e0d747b2419f8b7a0a9c3b487410e9e13e20c3c46f235505de1808f5b08fe070c02e815b0b76103c74884d907960f4c7b48f6d1ece215422582a10f320fb47b7415b8386089c153876522ea1cec26c8f6d08da3fdc2b780751ed2442c2858540827f2c6409f83db1ed20f4c7b383cb08be2164235841312e205ec20985dd06023d6c7b58571195a12443d3879b07da3d741498f630cb632bc0c38582827f0c047ad940709b213947b58f57027e3d7c2eb85cf1ee23dbc23781c300b615c432a841d181a125a09fc15b06023d6ca0385bb09ca3d5c0e1813f1eca27448158f6103f23d620adc3011eb613947ab81c3280e16ec099846f1ee204fc7b286eb05ea224c13a413f869a09d2099c1bf02b63d7c09f81771e020c047ad819f1eda07940f381e11eae3d947ac8239069a01c40fb9021090a04ca0fbc19f1eda07947ab81771e020c047ad81531a29067e0bb8f0102b63d7c0df80bf016211b40cf81492462) (q (ReplayFast.packedGroup 6 0x4e47ad878f0786003200ac0011eba089c0238f010066002c0028f57006a02d46db8db500c6019c20c81511eb62ea42108f671ede034c1e990c909ae16ec87d87cb002a1462000c0471e02028400080a70e262ea47b380a522ea035c03980751ec2332c7b440d7808e3c040028f5708323fdc47c40a5806a00147ab80471e0200040a88f5b014e1c4c5d48f6700aa035c3d280cf1ec6002c15382710b7604e414b8f6f12ea196c0528ffb1ee1035e0238f0117523d9c01a80af014208940a940a78016011c78080051eae00040a88f5b078601640508db71b6a46c4006878f02720724138872b1eb208947b08803055e06a416786de801b01cc038800d1ec23d6489482708003002c0028f57008e3c040078f6302620edc00087190e360f0c39987071eb60bf40e1838f0fd900060238f0100c6035c00080a68263003c7b1800b0146029c06b871d0e8200d40028f5703a23db40e48f59001602bc0238f01014236dc6da84e101a604c47b382750cb619641ca8276826301541e9802b09c608ca069c0051eae07447b6804701a63c0206bc0051eae07447b680471e024a44069c41f1a29029e0028f57008e4d1c78040a3800a3d5c0238f0100e601c40518f611eb244a48b5400f801600147ab8035008e3c040678f5b038645ac1a583c1000601cc0388988800700147ab8035019e3d6c0e180471e020164001400b800a3d5c01a80471e023d940e7800b1ec6033c7ad815101a62fc4005c0471e0201640028f571eca073c00591ab242e47440538f5f069a02b4007813a814f00147ab8f65039e011c780805900161e3c38980d71ece029c01680331eba08b401a80af0142054a053c0051eae3d940e780471e020164005878f0e26035c0538f6680173d940028f57014201cc03a800d1ec23da40058f5d045e51947b380d70e2646c405682851ebd002e00580051eae3d940988f5f069a43d43b290ff027504c67b280471e0200041478f6f0cb61084033871b0e0e109a053c0471e0200d405a80a700cd035e0238ba91e01029e21081cc80d313647c64005806a011c7808005019e3d6c77880d71ebe029c8d8806906961cac7b08005008e3c041648d911eb9035e1af8069800a079409980a1028e029c3df8035000a033c7ad80b3008e3c0426f84e51ed63db40e388050dc20df414883b300d23d747b283931b21029e3898035000a033c7ad80471e023bb420f8d92800b137c7b580471e02107c2728f6d09be3dac0238f011ec6029c7af80050f4e11b42b58491092e0f7455c844b0cb21c847b740a7806a011c050839901a100d601a80a708fa04fc7b640a7808e3c0406b8f5f026605dc7b281311ec2029c2dd88fb23621c4c09a84df1ed60fb440c4135808e3c0406b8f5f026605dc7b281311ec2029c2dd88fb23621c4c5d48f67006a3d5c0e481d11eb23db403c84e109b2030c75d8154814f05dc7b28035008e3c0405381351eae07447b684d91ed643241434135826a035c7af80a7008e3c0426f84e51ed63db420f856b1d2200147b487a709220f74225417782ee00d609a80d71ebe011c78081871ece00d420a8a47121e01d43ec418787a6061c7b0807b014e04cc0cf840f0262030c7b282ef0735067e0238f0100b2029c23b8f6908fa3db442a877508fe3dc432c8305076e061c7b08133033e3d940df86e11c8906fe05380471e02016409a84771ed201d439a874908fe3dc432c9155057211f47b680c1030e3d846db8db5100a3dac26b84dd2949067e05380471e02016409a84771ed201d439a874908fa3db442a877508fe3dc432c8305076e1b8c94788050a8a3d6c7b5856902f24f320c3c13501ae3d7c0238f0100b201cc11589d1120246ac2dd877315ba2ea47b383d31d223fec7b48f710c120ab20c1c1c31eb505de0e781d3123904d62368f6d01ae3d7c0238f011d4604d414f8f6508de11ac7b88f6900fa34ea09cc34b014204cc0a4812f1bf1035e1478139014e0bac7b080471e023dbc210817704fe3d7474880d682ef00cc15d822900ce1c4c903926281af08b40238f010272030405c80a11ed2035c6f88f6700aa054e1e9802a8273029c17c8133051e3dbc0d180c3081a04e209fc1bf03a23d5a09bc035082a214a053cf63026e079405381a3026616f409f8f7081d7089c019885c814f054c7b881a3008e3c0409981831ebe05dc75f80c31ec20b9c03988fb1eca1d9490b91b10e761c4c0c392910292029c7ab8419039e0d3477080ea830f011c78084231ed61364770884f1ed9060e0c181a30266103491a418383ca054c7b8813302ee3afc7b088fb23621c4c0238f010e86011c78081cb00cd05de0238f010caa067c1158f610592089c7ae4153834604cc09fc2e90ebd02961e983db1ece3da42098844808f2b2409f82a11ede196c1808f5b008e3d5c052877f0e82137c7b5841d0f7a23ca052c3011eb602849478f6502d6487a023c18306023d6c0e1805d05423dbc32d8047014a3dac09a87ad0e0e4a3c7b28975052a3dc40bb8f5c826b11b447c40a5808e0c047ad81c300ba0a847b7865b083a189c11c8f6c808f0c047ad81c300ba0a847b780a5008e3dac20e8153181a2ae2023c0751ed211dc1ed83011eb60a847b781a3014236dc6da8e912202135c2dd80470269060e1808f5b0ae23dac2b788f882b711ec1748bd88273) (ReplayFast.packedGroup 6 0x42c492e4a699f62386499a4a47a80e438a51fc4f109da2ac2503c04529512466073891901fe2502167c2cf13f9280e56b8adf0bbe2b3a240c6ef09021bc20dac1b5037a14aca0a45518062055c03145478aa2151a4fdc6970942128c9c78e2e93d30fac964813e93af1a2c34a85da93a3097405049898bc6161c6de498788f610fa4bac3a72879251e2fd87a292871adc1e983bb081d24fe04391d723d9029e24e80a70a06041c1e984ca905b20b45f6491d8bf21e1248ac1d928d9243e00b948292030c5ca1148fb8aaa21d247cc07705b121e6662884c81ef20bc43c8a3f01ee2d1a078c14301e123d662385ef18ed205e02a881691e7093412d802a91bf08dc0fc8281066d22c624e8ea4914f295c2f68a689127224ca5c80f901ee2d12449c993123603fc4a1488f87262b8a442c0f122b921b683691f520e921765f784ed17e52156300949e90a707cc0f689f2909f12942ae917f0d6e378c2734845871a280a056c2270a8202b241fcd4f239e29a241ac4a50aba45fc35b86f1254a077c6ed481d99260e145af4819914e30b2402cbcf071227d2401c68b0d061a4434b944a8ff72c0c1c689fa8fdf1a5434586910d2e08ec9378e2d0bb51fb68b1945d0b0106560ca85208fbf1a7c5c247d9891e122c6784107820e045401547cb8c064cf2132c0df04c91f1634f883e8f7f20aca1a47bd8842370a0e3c52f038d1ece30e901c82b701f40ad47ad857222c23d4c53327251e9e2928cb482c7058c88447a58a0e50e23cdc31b28e91e6601780668f2f185c81d478f8a5e3f323c6c5271c7107360d781cc8eff1adc9394775893a524a0eec1dd22bd1dce368847f0da6442ca4480108edf185ca074769894a466a185c61706151d9623792a88ebf083c9ce474f87464dd23a4c58f26351d0e30d92ca8e830ccc987473f87a6509239dc0c71be91cce063914a8e5f014489147278a5e160a391d1d1242e2bac6ea4455809e0f5422a84008e4302c4059941524f60384473471d8236042c8ae471787d613b4a5146ff8da6401233ad2290d91197e28084188caf185c6d5464f83324802324c22f1c5918de3688daa8b7f16fc36246338a62446206ac53101a9189e96b87228be713c49a945d58a5a38922dec1df22e516d62798fe2837f09440df45718a5e15fa2b5c603288915a62c385e30b81157e30d8313256515462a88d6b0c5e35c22a8c6250c52359a2a3cd6f1aea188c6b9454580de016481f4541844e0b1c01c92b68a7b157c43640e981d20cda28cd4b30cd513e629984ca89c7131c166449786e20dac0924493893e13fc2a494291ba60f546f187c28923163497d4485819e0882241d1db1b4d11d630985b288e70bc41414427a3f61f3a211c587027d106624e8e5309960fb602983d308010f7631087fc86cb0bd437581e722f60d921cdccb709ea25da1ccd37f197a0f9c6764395863e03421b2c2f503ce261a155c15105550d8e32f86de861f4c94a368e3086031ad42ab82eb8c861bb2173c9b3070e27a2167c38f153904d623c8134832b06440ca81e10a350b36029928d08050abe00d802502450ab60128029269e391c201429f96360fac58e4287823204248ae427f80a6350a06ec34701b909de41a827701f203fc49f4277931a03dc5a0409f818e027a13ac4670a524b0422f427191be1bc2132c1650e0651b40a3416f88e205ba11cc0af016e087a11ac0e524d508b62a88580844b185c81441fba94e36ca0f2ce3d04ce02820e9c26727c5073606381c58096026a001c0031aaa07142f785e91aa507166aa81c51abd072e2a7886c838f19ec34290da838b16646aa93aa837f38f42da419f8fa21e0433a85a0830f185c12d925e83070c3ca5a41778c2e055618d866a829f4fbc1a4413f87d6167a09dc3f7229d04e630e82e0826b0f54960413387423622098c027003a0482073c0e701f203f44e940e7947603dc5a14005800a3e4c7c782bb1f21035e0f0913681a7127c3518e7309a213a41f18e5481571274a4e40a78a06394a052c3310212398a051c6d124720ec2050c61b0b6d011e33d913a806b099408f8348802b18749ed400f8c3609748fc400d88aa4c52005c94712c20e4c4a84005800a41c41619058800b0b1c15f905680071dbc3d4916d19c5000600280471e020004005800d08da11bc0018f6d1ee23d7c26c829f029e3d92006c047001a034401a400d8016000405580051eae00d40238f01019e11bc7ad8f7108da000c0a88f6d1ebe1e5c94a8f64801700041a580031ebe11b47b680ab000a3d5c0238f0122d6136420c4003808e3c04236846f1eda3dc42eb80e6800300047af800b000a3d5c01a80b3008e3c04099800302a23d6c1ad8eea800700147ab800f0306003c00580011ebe000c1b180051eae07447b680471e0236dc6da80e709c207e2001c035001e00147ab81c91eb2002c0008f5f001a000c7b180b3008e3c040508133002a3d8440e8d78802b200c1068824801f00047af800d008e120c780400d80e649bc7b04001801600147ab80471e0202840008f5d002a1c64399800d076e0f0c7ad81c30fda07ec3e2400d808e3c0409980011eba089c01a80b30016005438991b104e20d2c006800f1ec620747b080051eae028c41291c903923d62006c0051eae00047ae8227002a1c4c8d882710016011c780805902a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c712845b1a2a44141048f6f036d389671281ba9e1314d41089441036e116c268851723250b56368822f0a6a1a7c36f82d50c3d134e29a8e73099a134c25184a108023c240278e2485ab1adc1178f8b0de60b542ae94630ffa3e947b889869edf505428b86f085ab08bc7c78f8b0de614d416a83131ede10627dbd41528da44da7b7c22f02161bcc29a8f6f03723e8ea0a83c89edf1bcc1b686f3041a13a4117810b0d3e3e4c2b186f303fe08343b883c301861d3ca1e82d9000609047b74f938da20eec01b88971b82008419b42d5845e3e3c36886f30a6a1a7c36f8077039a022c16a83c907764c927c7c6b7045e3e3c1178535217e08bc29a8f93037606f4a3e94309f273e2c36886f3045e1a7c048840106da379a7c8c11d1f1f14d4a3187fd08f6467a7c5c3750de53e061d193bc9ecf379c20046f3845e3d9c3df86f31c7d3c2653b84008deb3c2454546f38de63d9c1178535023a3b1412c837906924c8c0f0855d079d0bde17b91690de91bce3798e3e9ef74fb43bd4f718d3e1b4424146f3845e3dc408e85350d3e1b444fd84d10de61cfc0fb8ffb1b7e175c9fd804f00aa012453b81bd054611fc067864519693dc61b5822f0a6a04747b488ec9edf2f8c5f5938317cd3db637e82d505453dae05b8f37817a3cda7b4c1df265d3d9e7df822e9ecb0bd479b82709ec724dc9714f61871a2862157c2af06910c3e3bf830e942f0e3450b4b29944a0e3459447858c2e1e127afd2531f512a8630e9144926f03fc07c893694430fac4b84a018712288225dc4bb14020e3c5504b099eba28041c68b089ebb0e141c489c498a7314c7adc38914493d66629838516513d5e1f58a169e7b4ad4a314e358d7238d279bc0bf1f793bc630e91029dc30a9417c8f769d4b494c7374ccd9962338c2468ccc9ccf14947524ab98cda1a9c09f8b94936b17ac7784899821e3b023e5c673027d08be117837f1dc208ba1eec5250a0a3a92117c22f07ba1f2c30a901d15e60e2c5458f15071a27aa3e5c22f17c60f745f58bdd17b60fac3e58be127f21fdc2f08be50c721ff23fbc3eb0e2e19b433789b50b3d1f2e2a685251d4a3ed42748be515722f9a1eecbeb17c608bc5f48eeb0f96399c1ee8ec916e11e3e407945307910f762948bdd11321b4435383dd15e60e2c545861d071a1b7c4f580970f1e49d45f0478f8cf61a042a687a70f1e37021eec7b315162f9c1ee87f69ccf1f2c5f58eeb17ba08bc5ed8e671d9315747d24e6797d62f8c7648b710a9a1a9c78d84e901aa399a78dd2ef23b11f2e71f8bc5045e3c6c3d987ca9e372f745ed836b1e353cc627a8ef09e372f8c1f58beb1dd62dc4353873717cd391677d89ea9a730df4405450fa7f22faa117c22f0a1e39145458d390c2a1b448218f088f770df44a9422f8a1e39143dd8ef90efe0c3c0598ecb011e0adc11787969e2b1b44861867b062e3c366bc8f77045e3c2e15b8e2d05da1bba289c0971bbe06ec21285129d1b0e145904e459d1a0dfc7224f0987162bca77dc38d15e53916746850f0d361b445e285a3070e3912746cbdd1d1a3bb65f58eeb97c617ac5f44e8d8f76143c5f58bdf09362264368837515e60e2c1c68a8b13d6187404b90c3251219ec5f082111f8e02c405f85591b810dde1bb89529bf3187404b82de90771c2ca55865c8f77143c5e287bb0c3a1f2e1c38a8a8f772f143688e3f2086168a287cbdb0a1e2f723b1c6170f95143e2878be317be1d8c5f3450f8a1e2f6a3dac4291d19143e7758be317ba2f7c5f583eb09362f9c21487b517ca18e47da8eed0a72450c88d850e8f6b178435b8df88ec710a41f5849b1076177486e84e922861ec43d587630f6a4eb43dd850e9dd73bac77d483b87d610a441d87bb1d193bee5ed8efb17b937e621483eb1bf13c1e2a98f009bf320ec6fc8e8c9e031ad47d983010de20bd47de4efb97ce2f8c5ef8be917d610a41f5849b0bd63a3479486211dd93bc697792429ddb1fcc9fc4eeb86fe3b861bd8e3e9dab14e48c94ec997c62fac5b88be10d4e1c5a762ca8b070e2f1275dd09d212e143481e4cd381920c9a65fccbf2736334a752c54d0af53a8e2a686ec9d0f0fac6224e678a4a13a44274e45a1862a2a71cc55d09cd3896a1881bc9c330fbc27c4e0b804a50c2704c26705c137e629c93909beb04747178697291937c608e8e2f0d2e13326dbcdb70691375629691029b6f1a5c8b84db5823a52326d9c5271ccd368e311935e8b7f17942df4d938c3636aa6c8c2591c5d16fe35286230b7d35e604b81389aeb185c7264d738a5a15ea6b8c5870bbe167a6b7c20d277d29de0299364937726ec1c68a769ad7151c84a4d6785da200a6aacd5517b612345f44d558912123c5fd4d39871e27aa68ac53509a533c6311860a99db4254847860920e933461d4946c861f0c3c992918a99971b6433146558caa196c8424cc5a4de0b6a65bcc3d0bda2faa65ac07923c532be36d857a9957133436b81f8981b100c1ff8bf18c3241120ced0491f26067481c47af88521eba5c2d0a909a1133e08384ce96331b4c34c84ad095600aa442c6931109183636288090fc616fc15d860c8c6b1a9431a4845a5760e144224723871a2d7a0cbc34d032e1c8c3bc4aeb8caa196479e4545829a151256bc07b23392b2669c89fe8c1711243054ab98bc21a9472a4ab1a15a) (q (ReplayFast.packedGroup 6 0x23d425283590a120d8c8064359894a18ec2ee840b28161af40d184e710ea23841ac8dbe82c713fc0b150338eea13fc815c4011161408629c84e528a9058e14085dd081a4edc33f8693227a102c35e81a309ce21d40a188e122ba281c72b811b0e5e058c1514dbf894a36fc80fc6d90cd5407639784d0a01b127434f86d31b7d281e02a934c86c7068c9f285dd05020ccc34a86910d3e1af43c692f70a4e4ad409d8a0706c60a8a803caf30bde2bf27f9d2930a393fb659585ef16c53fa69c48c829fa733042f78d1e9f9f26942f7897e9f9b31542f78c969dd70e345084bed97da17bc7754fcb870a31427e4c38d14b93f1e051940a9f872f541c28b029df704340154eed871a2d8a5c3cb8713e93a7e34985da9cef2e5c5054df1870a281269cd267167d152e2a5919297db2fb46144d158c8a190c0614bed8be23baa5f0c10b00552f7e1c28afc970b042c5c249cf939e282a5cbc389071a2c425c3c38d15f91c8e3918a5496e329241c68b5295cf2e1c1c28ae68f871f0c5c34ab9894e4e524f5ca1f071a2c8a4eec091080125f6108941a91a70fac39b47c387122772269cbeb01ab1f0c26980d48f87034c4f547bb8c2a19aa372c3e30ce313fc45844d3871a0dd457940d58946034e26980d301aa19c43728be109f6447c4a946798a6a19e2372c22f224a201c8578be117ce0dd437a822517be14ec37281770bf22f92338c0d509a634e406984d301aa2dc411786a70f76234c1c8837d17c2449440390af0e9a448433847bb97c22f7489288110eda07ac10493051cee19c629c8bdf0a563a7c252867127d1035626980d30a6208443dd822f0f8625f43a6853909fe03523ddc4d301a61eec117497d89d2160a3ddc7c317ba25f427a87ba92fb3b543a647c387220c8492a450f905627ea269c0d30a1e134a39cc11d105627ec8b8450f9d8a38fc7e186911b21134e0698005075a20b411784d30a1e2f843a685390a762f7c29584a51d3e4fa433883791c7d19c628494170b371f0c2058e9089a738fc2988ec50c2e393436982d5a2160042075c0970a6e06e2069cbeb01a6391406983750945034e2cd86f51c7e2dc4075800517c62fa45798bed1dda1ce41c880d309d20b54088895309f646445f042d589a6025c16a40d38722218c408876d17d225f45ef86710a6a034c5f3497d97d225f4338c0f30ce209041898d7917b649542468be092fb25f478e8be092fb39dc0f58ec11aa91ce64318807215e1a9c74b8be68b3703ac5b8822f17c61a9c0028be91dda166c274897d06ea20b22cdc11d0a6a37c468a837784821ce2117c00517d903ae5f580eb0dea38fc0028be317ba2fa45b88af317da3bb4355838d0656218c4f58809100e08bc5ef837709d22e5c9fc43778fc63c6c7378bdb07c6377c2128be70c4a4eb2117c7b709361c04a2f859b07c60fac0cf822f17b503ae5f58ab901d6128c5f18bdd17d227ac1bb89b5071e2f6c3d98a8a9b97189441d4ab995722faa5cbc54901a92ae677680eb000a2f8c5ee8ab909d213d49fc8953172b082c2a4858095732dc43538bed17d23e2478d880917b61f445f393871ebe2a2a4bed13f17cd0dde5ee84f506ed144e2978fea896b2e5c27a894a845f03cc11740eb86ea03aa117c5370a2503ae2518eed01d60de45ee895309ea2faa075cec5000a20b41d680eb21220de4284853104b2417c5f18bdd17d61b244be880901e61f4473783490b3612d419483310ffe389404b8ab881d7001441683ad045e03aa4bec6c91012110c43b8bde845f18141bc829d052e14247628be31af208bc5ee8beb0d9220244be86a7172a03cc89793991cdd2e56298834926520cc471280910816053a4becb97173a26d45ca40eb8c0a0a3c15082970b7641ac7a080eb20b920b64168bc4845f25cc4bd897712fa26d44b84005800a27ac77d83751f8d0016002822f0da2195c545838b1b962bca7e3c6d1045e00147e1cec50cae128a7c8c6b70aba1bc26e5c69f0da214d408e8d750dbe18547c8849d09a251f47db9350800b00141c68dcb15e53e4e7e286ee800b00144f54dcb86ea372a39cc3e30e713e3e24e93949e131b741704dcb800a128a17dc55d1f19067617d819c8de70c1c90444a38b462f121f7c0b305e60f1603682a2872b02cc86c42f78ac6030a002c6f306fe001216ac5351ce613342518e2484e70f14240415b81a24c92002c22f093a1adc7c9822f0a6a1bcc1f781b905aa3c24088811d0fce042c08d86d10d3e3bc456d8fb70aba518c3fe818d1fde0bdc3788dc1074609cc776839502b6001454543ef8d6e08bc37982d51e1205b40ff820d0216047408d86d10a6a1a7c7788adb1b96132c1f78f8f0ac63ef41e8822f0d3e1b4401580c3090208dca1e93b09f7b0e8497693249f1f3e940b084e69b9708bc37982d51e12372ca3886d10d3e04741068f930216131c7c7856308be43c48f9836d23b53e4e11786f305aa3c2424e86d10a6a1a7c36f845b011a3bc48de81ab00ee047408584cb0d6e3e3c2b285631bfa4c9437782e907913e3e35b8fa51f253e2ea0a91371ee315643784f6f9dfe02348c985570ab2030c992830d24a93c2636885350d3e1b7c9948f09291a116c22986b7037606f4a31820d03fe50c41e78699222e0bac061932528790bae35b856305d53c2636885350d3e1b7c7848689093e) (ReplayFast.packedGroup 6 0x17ae2f5800f20791e2e06382dc8bd71e2c2f581630d82134c824905704c24272824d0852091095e12b90a8a13b068c2ee933f26b142161ba90578f161bd2824c78b097540f63c5903c9f1718746d74e339c662f0a3c5d049001e415c3c58f8aa0af0dd42f8878b207d41263c590398be217bc614478b8f16409e30b85dd25713fb66ba88bb250200422aac5550ba93e3e34f8f8e95d31bf415147af87162a1a3c5c7af26ae09843d7949b0d8240e43c587ae9383102c1b147afa18e0dd457445eb8bd6003c3d789c11d891ebe4e087af1f1717c45ea418d9f1606342a6827097ab2f541c38a9a9fa708fc1da49c186ea27025f8c26117e13f3e1c98e969b7f14e49ea4acd824a00024e0c6f50f5e17c481f49bb867a1c324d9c9bb210a415a3d7c5eb001e1eba0cac52503291ebe2f593570d82526c06d82610f131e24536838d13651e261c7838b13811e16571838b14f917ae2f580050be217bc3c48c290bba1e123c4c5eb000a17c42f790490f5e2b341ba87888f5f17ac0d185dd0efe18e47da85651b7d1dce07e87ae8bd7058c36084d3213a17c461487730bd6432c2ee861704b20c5c45d82e10dfa3f3693782a28ee70de42f5c5eb0ee63f4c7f68fcf185a058c2f78b9f0d4e03f427a86c70cee20242ce8443202d1dce2f590b10d4617ac86581630d824274892880908861dcc26985f113422d7c68d80fd071a0e1433b8a55192609041898d79202e3a361f28cfe8ee71dcc18b86170bba409c74690d916213a361c28bce8ee7058c5bd45eba1961dcc7f685eb19aa17c46b0902724f117ae2f585ef19ca409c1c28fcc8ee7432c0b186c10ee6427474684d30be213c468d4e8da13a409c40e8e8d09e20e1459f481d98d213c4625477382c61b0484e837d0ee6134c2f8881c8ee74274865837d0ee6177430b831721b2427486dc37d179d1dce0b18772a1b34c4455850b1a98640f254ad0b11529432e824837502c61b0406a90c78bde2a540b186c101aa17bc858c387179d0e6e6f2839aa13b058c847c6c10bde134a824c1630d822ba4269503d82c6401e36080d49bcb13f4278898a95d317bc80389d387162a523b9cae917191d061f993dc8dcf30c42f48be88d73024446b4645a58a0a8a320c3f122dd16c69e7812282c719040b187730da21ae432285b1093a1a740d185dd0b1a1d049ef86e68c8b190432285b18b620dac81b483386e21422322c1630b621dcc368869d0d82068c2ee858d29360a0498e800f27be102c3228643207a412436e861926b230341b5836d087e50140278a071bca0c9c0678371016241c40de91370a12202c41989d30be2271280ec35b05453fe62ae85271f1916c68478773128616c2538c4a9075d19063b9816303461774668877f11c2101a2d8c5b106da058c30d908f06722a5c2f48a708b63058c2ee85b90b621a542c781a320921dcc35c8143250a0e8412e8866874f0e9c3208ff88dcf1b9c9ac840b20391b9e1f986e6a12f0fd48b7508f82c6003c83bc36d10cd41c62a9857e9bcb15746f25037a0e217949964773a0ee17c42f2903702c61dcc5f2508586720e2c4dd5077a0ee17a481b8be8a0ef40dc61890370ee6058a561c38b158541c65b285e9164d416695a8dd2952f0e2c54b503fa07e2c0a82bc38f13a540fe1c58a9a8ee71a740d185dd0b1a0a0498e840b0ee610349ef8371209240fc326504984c60944015503f85d24d6450383eea07b068c2ee91f925fe098c01546778d8e202422187810cee0cfa072c0e52859382630d8e08a077163c2c88518a03b1a740d185dd0b621b5436e901c8dcf16341fd86e683a714640e9454f8a9e15fa47dc49d09fe23ea81bc163120240da81cc0db135d40de0b186c101b60dac3c589ae8e9b1d34008456783ce159a1d7c6bf075d40ae96782dca04f17740bb40ab8a0602aa810c58f148d1e2e2ee878a843f02d405f821e9ee3445c9e743a98d720ea47b84c4d870a3132806cbdf179d3fce1c4891293eb0e344fa4fe9933213b44c5416382c63fa41c2836b15f93fa61b68bce9df708ec16d4de3870e2a5a0b1c1630bde17845f24cb58a4a1b7a04ec01901392fb68b2847903f514f6252853c91eb36cca40916483f7127c29381fa90eb42a434c47bba7d2378c8f3474d807a48ba388c35900551b9e34f90a927fd0b9e1738389071e2a2235ec04b05c118ee1c38a928a33047c77d41b5803202440da44cd8c2a1eec064843686c71dd48154359a92213320b1c36d06d6401c5f683710bba102c0d1816309d20e141b184fb09ea3fa443a87751162100430a92e90a321c9a0b1cbed02c6247430b886682c72fb41b883390bba0a0420586bd070a3f34351836306b218ec4eb840d20421b9c6e988f524ca058c43a46e7a04e198a31dc38506b22fb41b883631f9a449440390af0d46177420586bd0346188431d86e70e220e4429c940b0e9a23d493288750d3e12743ba84ff11624f949ca918709cd21d662285ef18d11d3631e863b0a4a50a46e9843f0afe1eec1918cb486b33f345f683710bba1af414086c11fd20d649db89d70d26408443a850909be0d9c1c8874d0a7623d42938e7d1fe521d635e828117da17741ac89d7204210349db8693034621d46dfc8e10cd10d8e4b485ef12c50d667f48bed06e2449440390af0d46102c36086210dce1c4481a83910a72))) (q (ReplayFast.packedGroup 6 0x3a7e1f18db58a1e36d2481c389070e240a5f0c61b04ba14d4050944d2676163c08d8be095172a2c6d18be884af098412b4e478da2195a6efc6351dc216fa66ace4f04da40ec7354bf18c2e0c5c34f852d22060eb47f6866697170eb41cf4b0d9efa079405086950069074e7b9861b257a50cc2dc83fb03a50ad615a92a3161a320a560c6230ad100de1dd803695773c1474f454f8a4a153a3fbc58d20411fbe27687f68c831a0c3f742ad80420ab2260c6411c8d095e88e882b04ad039626080e487771adc1dd4ab38dae504a51fc00519a919062c786408f5312843d449fb8daa2fb2041c02f01050ab600d82ac80cb1084032418d831a2aca0f2cf7303c9244e2c48fa91e2e1e0c6f083e304820b04596488b885231da160cdf92766377a15aca0b122607cc524418da7e228fc27b8ac081a70de436080d3031a0ad427482e70cf213bc4aa838727ad0ad61b580d30dce1a9c069818d111611d488d89fb12aa1b042848ec5292a2a542fb858d04c22fc49ab936f20c64d3c5ea82b520f2123c24582c1157527ee1b587bf023a27ec373948d0d4e0f8c72a8a9504c244720c6c0d3031a222c37b8a8f924a0e1c4b2c96509ea13c44b1496592ca13f4622488b81a60b9a0c6c0d308ea446c0c6824104c24e0c54a418d81a60b9c37b89550a621aec23a836b0dce1a9c361880908862a3c54a85f70b1a2fc49b783e3097e03cc1a49351066206344454a8f86d616645c549559792228e1c38a8e81ab17dc9ac40d38d82034c4aa880b01a60dac12c800f1146306c00786c101aa3dfc53fc48f1851228e23a836b0d9220243e889551146034c73784751f52003c36080d51ebe431a4aac8a301a60dac12c800f08ea1b043df8d91023a14d46fa8e5307c6189c06a84e90d9220243e888ac92a3320c458c48918b922b64568fa9183612245fa48ad983a12245fc48a392a2228c75684f514fd228e880800f100a034c1b5825908ea128c4298bcd091e3dfc855485392a213f41c4885313b21b2435388111caa1d141f183e721f6105486080f302bd034e1b5800f1162448445186c1115a13c406948ad8d82255427e80d29147448445882591efe0dac00784750d92202440390af1146309c5bd8c29115a1a9c783910491470dac00786bb08ea228c5c5c6c12245228e23a8c05180e2e2c4518d890fe6154c7b2512191623ab453f84f512a325441c4890894ff3ab4007880506d611d436086c922422022458c36b04b2003c78e849d1f7e3df408f84ff075a22c4205840d0802526430e88292109242e485838f1245276e4ed838f14fd448e7c380d29cdf11d460e8c050fee39bc9298bf8a2433e1c06a511d90564cfa88dcbd322330e1c54c4bf18bee2fc2887c6190b6543ee87d8bc6a20327e45e95037a06e301c78d8bfaa06f2e2c78d910116e609ac5ff4b8ba21e31cc81b8b8aa21f302c1358b74a213431c72a510590323a5c6164f7f8bf23dfa4fcc38913f144066329037171143ee1c489eca1c7102c9f75049812a2fb61708bed05bd3e7e6fc8d7917db0c1c15b46278d2e0d0c82441fba102196484d408983f610fc05f812b17d900e622382b90332025c7cf80390c4e0222202c053080943668a982a6a08b0fa41f389809eff185c18b88f59efe331243ac0bf11e91ad635a86d110e9222e82286190dba0f4c9a782b5222211d4a0283ff009e389482c83ad0d8223742849063212241e47cf82c3111518e631c86689bcb11d44bc8de509e213f42c48dbd1301432e27884fd1329431e1f483e717dd42c6350849d1e3a1dd4086939480af024c02b4e8b98162f241c98b749a871a8413f8e8b1a8521d68ae8874a13b13c427e89908b27164c9b94e138da6384c2529394a10b1a849fd9394a0af1a5c824c7a9065e146409d93eea07b13dc27e8956a06f1a9c36188090fc64e142c493a728fe004a2b1d18b0ac64c92813caf707162a3a558ca3b071231ba135c6251561045e08b8f1c84af04746fa948d04d6095a7f4cd591aa63584780c62f15613a7e2a68f009c57362471587f2962718946ab4a0d96260e345064de383c61bc26c6c38517a12e5e35386a51761061e04881868c8b0c5c30b88bb214e096432249cf972e273a662ccc5054530d600d824d289d227e44f8c34984b1adc0618d8d0aca139a54bd46d1c62462a53ecde317a1292e68f84f51349287e5aa838d1495278e5c7838913c523164628fe890cf4ad428d86891d3d0ed64e98afc864b02cc05880b5041a0ed419246e796de0e1c53e45eb90ce1eb4536454f840a153a2f4c4f514690abe19782ae88eb17ac23a903d08ea17ac2f886e688eb2a5c2f48a1f02c61b040d185dd08ea034a54bca1f0bd217ac8138375097517a62f58a1f204e068c2ee8a970bd211d6309826127e611d434a93668bd317bc2f585e91849409e0b185dd189b185c45d8259062e429c17082a306f21bf254bca1f14470dd41734a1f82c61b042ee8c4d204e134c511949f0d1a364c50f45d58a92175250fd0270bd62a5c50f838d206d3f2e29a8f26989b17ac0b186c10bba288c8138a9709a640dc12e838d143e1ae41898c4d0bca3f2a626c5eb18991ae630d86b8a05740ac16d50278bd617c43738a97a04e288a35ccd790d720b82511ca970de9287e50f85e5144540f637385e517c93c9e79380da952f17ac2f48a9715fd) (q (ReplayFast.packedGroup 6 0x1fbc6ef8b7284d700e4373815d00723b8406984750d8209645f283170c2e20c46bc8bbd275220245bd91091731057601c8ee101a611d412b8db507c60574803826b0d92202440787d10e163ea44c68b8c84d736d41f1882b04ae364431386c910121f447d48bab09122e820aec03908ea3b8406986e71b6a0f8c12b8e4716f62ef472a412fa74e44fca35931e807300e438689f90e1a00e488c84af113e12bc069815d0e1a00e409784750d4e1b0c40390af101209ac47687450eee3c6c75287488eef35646a890f31ab91d266858d0521e634323a2cd29173a3482135c4750d4e1b0c135880882bb00e425780d304ae0572386c03917a5171688b92a4895f00e4580803924b104be01c812f22350af66908ceb131232ea0facf71024504be0978039220104be18b84750d4e00e436081f5025e034c12c8d7902ba09be6028c271e362fe2135ce6f184d05766da83e3184e3ee4617412f825e00e4930412f8072440401c812f01a64a9a097c0390d8207d4648831708ea1a9c36188090fa232642c38ee104b235e462f92ef0b3e3a7c636403980720574173403988ea0af401c8ee1095e1714069815d071204bc06988ed119609ac4ff412f8712186c15c86a70d86204c3be88110e8a203c385875b10121f8c3e88749293e43342c2869507c6398c079870d04de28e44218841025e28d23a4c61b10521b0c404844304c21b042848749115a0a740508e090d2a1fdc73180df009638f23a4cab11432123c51a44af8b8a00e430d8ee108ea1a9c15e86c310121f8c0ae87490eee186c069847511da42ac14e8d39095d1d2630d86c31012110c36087490eef527c866869507c6398c079870d1d591d2613087770a1222b4050829d0d2a1fdc7048e630096037c3a448ad8c3620a41f184bf01e6398c14e8e091147013c9fd45c58072186c770882904c22c340e983fb07e64f8c26384c9054218b472644afa66a171215ec15d1dc200e40698be505cd039e48c80e71321057601c82bd1dc2227c25780d302b912be23a8039095e0af477080d3113e1a9c361880f0e1623b45ea83871526123c54542bd895e00e477080d3113e2f5453e8a690b7e0af4544489f84c22ed414e80a504ae0984400ce091af2024461d81e48eef319c637848f1889171664e889f227d12be01c85ff0c2617148568809088612bc13090cd23be0f8c34a8b0b0691171601c86c103ea171425782571145171601c86130bfe12bc130825723be231c3bb44af8d8200e42f581f58bfe09745da8382807300e42e28a9482bb0e1c53e8f01153d00e60fa85c51002034c45680391fd209ac1c48d5714b2460c6ef8425152e12342148d4d1ba634da01cc8ad1002034c2e2815d095e11d43608605007228fc476cd890aa638ac05f88ec947f142410e82b520a500e601c875f9b12154c3af8fa68073200406988ad0d8218140028259067217140ae84af08ea142401c8a0b99fe30a42468c1a915b200412c80d30b8a07d40ae8317141622b41c48a511e022962456ca3f0c2e0b8437e86a1215a20243e884af08ea35e41fe8a9707ca172c9dd88ac947f28fc7808cce952f340c7808cfc9417200412c8617062e22ec0ae84af0d8220c4157888b9c5a199a418c3bf0efe1b4412c8617062e0b8441886a1030e4eec04581b3029e142454b84a70cce0bd461248018b8a2f7c0fa47b38c4617020fac15d08ea1a9c2e286c31012110c8068801141625a407c84bf03ea31dc62583e50f663172400c0d3191e11d435386c3100e42bc4458c970c5e2064400488b81a6323c12c86a10da2222c649831721c235e4458cc831162312a445d1831bbe109462e9463111532e63538950989b1a9c621cde1200d2fc678d8a819bc2310a4a8cde1000917160ae86a708ea1b0c40487d104933eac803415d84922554124815d1d590efe3688d7482bb3b8412480d308ea25440ae8c03215a20243f186a71caa2604863415d99723c04540412f83e6057409785c50b820d343b283be92a309643538c690b121b0c40487d10fc63ea41f18f6284933b8412482e708ea1a9c12486c310121f446da83e31f522a52124c249100a11d435386c310121f4412c8db5105638bc37b83e3200e189c456424988ea092435386c310a720243e88fa907c619c46da8853200d232e5358f0114b9092623a86a704b2034c19c8f7f191e232c27f8fbf17e2325c3238c930c52092483248cb9196320c10e82b5189612242478c5d192614cc62682a1086a3faa465c8cb04b238bc37b8c4b0c4e25427bfc4750d8620243e88fa907c619c46da87e3179a128c3c190fb0a66187424790ab11760a9470a842508b93d9637c80109ec70b04783cc570f063112782c7831089270627f89c099ff33fc775c48f19ed0bde2b282f69dc31b041c14da39dd62c525ced0f31a552e6e5cd8b9d0b7e4cd417c8d39854a263a5f2c5ff18992e665cd8005173251443178b9e95172a2c5f24bb59ee6186c2d987778d2a1dda01cd0631af200e4144822720dd2ec649b8f6313892a060028cc0922734e41c28913163926365da8a811b462ec24c0d3850b123954493c24107c60b02137c98d1322162c6d186350b7e249c15282f904b209bc4c789810c3633c47d4898a8eef4d9c9f942498b1618d431185bf0452183417e8777049126c61c4838713613b161c28389137d) (ReplayFast.packedGroup 6 0x17ce41e82dc822f09ac2f98117108a204c73b8b091202122c6d1481393921a9c23a88d28be700e41bc84330a62045c353803908ea1b044098f270d8a141c298820b1d8e20242219059106220746328c73190217cc62a483198de314463085f318f9207640390af1b7e4d72356cc6f162a31f43568c9a9027045c353881318ba2a0462b4813886600e408b85070d4e11d41fe863b18d22c4440e8c4b07ca42644dd829720c118ee39b83e71d0d045e219867107c600e488f811708ea4ccc73b861b07e6124c8688555a90e15543fa8010896b18ec5e6443384d612d421988130e1a13dc7ae4813896a10cc29f84f7161112d601c8379086600e488f84b50d825182266c38515ed12d62198039223e46da219c03906f217ac13584cd086612d41c2870d108a123448091f6896b133425a47398a061a9c74a83e3070a1cdc50244cd80720de426646ad8b16126c35644cd899a10cc1c286e8899b133401c911f0e71133621983850072447c85688090fc61f443538475102613343538f1b17bd13362668b329027447c489443380720de42f5803906f210cc4228b09091214fa219c4330d4e00e423a911f1026099c08783490d2a1b0c050880907c620ec22188312286316463a8489188d20ee133810f06921a4430d869d200920c66338c5709123112409c6a708ea1b0c40384330072204c373882d1796126c380858b001e2f42416c61b0d3a1bfa409d11f179110ce135847510261a9c36188090fa210cc5f888b0902700e488f84b58d4e11d425a47c3841622623d9c68b1c5a359c377477784161c9a3a4c5310d823c9a3a2c00f16aa123c591473984ba184c2ff818711ad1ba66aa8afa899b1a9c8038de115ed12ee05780b9064d094e129814e893316242cf84990e0107961f181e4896b1b0c40487d116123c144e744a3899a43a2219cf0718d109ae1bc803883a7127ca0191648073074c01c897903a610cc4b5803909d209ac1c489168867128c01c84fd03a6280421944a383a600e427a84a309fa32ea251c03909fa074c274867916020e14219c1d3189d09ae33c926083a709ac0e9803908662534278894a8867074c135894908660e24483443384d6074c01c894909d219e4219426b84d600e427e81d30f8509ae01c84fd03a612d401c84e903a613f433c8ae683a7074c1358a8f007109ae13581d30072128c48184e90cf20e1c1c2891e8947074c1358923007213a41c589350cf2242a135c1d3007213a427e84fb04d64da41c284bb0e722bca135c03909fa2f120e9c0390d8209ac25181d30dd20e247c1473ba13a25ea374c03912ca074e25187770d4209ac353803909d211d43a2852d0e92186c1338cd503a6440c586829d0d8a3824403873b215e160400585390dd225823a4c745094609ac35384750e921b1440487d10ce20f8c7d48ff28e931d1425186a708ea1d223a2c4a304d600e43a28389122213dc48644a3807213f413584a28eef1ddc135888107120e144824777807213f41358b088e2f19c41f18fa91be11c361c489cc8a7f2c3c504426b8d4e00e427484750d8214fc35086790e2e1b1440390af0e1a1ddc298826b0c363c9c46c87b309e225ec7e7897e84d71ddc38687170d4e11d43628807215e20243e886c1007213a429f86790d4209ac80384f11bca2a843d9c9951f9e26423bbc03909d21ddc29f470d8e2e1a9c23a86c5100e42bc360803909d214fc33c86a109fa13d43d985310e1a186c46c8f27197a3f3c66047b3807213a43bbc67911b91c5e01c84e90a7e19e44b2453f80721c5c3bb853f0f6603d449c47b3870a1c5a3bec93909da24ea29fc6a708ea1b1440390af0d821a7c3be83850a7e24f430d8fcb11b225047e789448a7f11d429f477d870a4ce449d4777807213f471f47178e2e217a3a4c53f12d11d164b384f712c51c5e01c84f5179200e427d84fd0d821a9c23a869f0e1a186c62488d91f961b143538807215e31444168e9718a91c3601c84fd200d1b9e1958af08a7f1b9439b44af8a6e3c9a124cb3d091e2c720aec11b021638f2069d1b325f2005201cc03902ba2e444f2803902ba12bc5c8824901a62eec29f889f150514fe3528bbf08ea1b2440487d1176635c41f18db5174a3c6c5d191b3150512be01c815d17221b042578a83001e2f941c144af807205745c88bb3150600e40ae8b9113ca0c5c01c815d08ea1b0412480d304b209ac5dd8d79175a1a945d187171f723a7c5d24249807214fc0aec03904920574386424988ea00e412484af01a60964373861b0e8a05744f1838913ce29a496685be8e8b2e3c5c98fb10c4629a440782a50e163dd416d46e78072092425780d302ba11d43738b8d171e2e4c2c486a51f62188c72a8809101e20ec3f1861d19e22e22386c9b113b51b9e364880f0eb60e244f189e70d4a162c3d94249895e034c01c815d08ea2f945b786c90dce20243e8838913be09244f046e7807205742578b6f01a62f9423a838910a62782257c03902ba3b1490c8ae482bb00e437384af1dc20574069803908ea23b49d488090fc61c3430d8b9b16fa2e046ef848b16e51c3623a88ed275220243f18bbd0dee2dec4c09036895f00e43608ee102ba1b9c135c6f70d42096487083170c2e20c43698d79075a509a0aec0390dce09ac0ae80391dc2034c23a889f16f62dd45bc8b7d1702)))) (q (q (ReplayFast.packedGroup 6 0xf4c1b148d3959e17b456f48d1996e30aa3e5c6d70da61b5400894990f95213e42784e691971b4492a85430f8648820e0c1c1038610ac8bc842e918f136495a878c8c4f40bc2848627069122c620a9088915b171c44b44e189c2160244fc50d1e9d223661d881d911a107440e483d907a3c9244ccf8309e613f451e4859a45a2ae4015444b90b2112c7f0488d903a104420f8f4c9103249456284f31259214e34a858f0fee3dec1a4484f817e1dea422d0511e9a054480a484383ce3daa420d0071999207640e8413082a3d4241ec415202910ee21d80c2907726ac2f689a28dcf073416c44af8dce12ba418ccfb1a1e12246a7481da13210847a4481380a6100a3ffc2171c611f2e2338e9a8247009c00e8122843702cc05e821a8f870bd47e947b3806200bc00046e799ba1b9a3bbc41508423e723a2cf4f1e7618247aa473995d63d5238bc2270a820a9a386c6191b5d195632a90a30cb2420a373ccd919c9168e2448d0e8afb188c53045558182482a29fc2e90c9513369648d70895f335c67044338bbe161c4f443d58aa638d218ece3d27ca3eba179c49b1e5109ae3e887e31f524dac9d64267893e074c1ea852084933b3c8ae93fe822f185c08b414f9af237e4171944a826b00145954117862e0a042fc8ae905c1044e17986ee808709ac0218b6f070a2b8a055cb7516f22dec3f78b728087010c88d804301564402082c4a50d6e38e2055c03906f202ac02192608157010c01c810501561f0c95340ab8086041429880390a0e366c65180ab193e1a9c23a81130d8a201c857800f193236fc9204113808600e488f8c6d18be32441bc83eb00861a9c23a8b010d8a20243e8810f8f96517a082c04308ea02ac64f8039223e31b464384ed0d4e1b0c404848d18be187404b8e3b1d4a324424d855518f502ae02186a7007211d43608617223e31b405584331026317c6488c4f09e23c6a055c0430072447c636861711a21a9c23a86c1190e13b436188090fa202ac62f8097095e38ec6488673093631ec29e8fef063a35e412085a081571a9c02186c108ea00e488f8c6d190e13b4361880908863c6c6488c4f1e4e0f94295914318f5010e01c83790bd600e41bc80ab008604d408286a7022e11d43628807215e043c8a4814e821f0e148fb870d091e2c22055c135008600e4055810f022502ae08b8043007204d40558105049215f41c28b0315f6123c71f42498d4e11d43628809070a201c85784430492082c8a48ec101e6099c5a393631685099e133936316561c5c5a84267969a1c5c5934249870a09241c282671bbe1d12133c61d16ae4a2c5a6424984922d0a0a7c38523ee4d8c50a4105820a0b9c02184cd029d041601c8043022e1a9c23a86c51012110c0a782670d8212bc8dc81130b4613c4082426781561b042578eac83cb01ec03b82de829f04d41738135029e313454a414f8072447c4aa81358086045c23a8039026a0de48dc41358d4e04d41bc900c8227099c30e8349029e1a549a4410581e6044c08281e5097d053e1338f730692053c34a91ee896314a4427411780720de408b4493865e1eca09ac6c510121f8c3e8863a822f17ac09a80390086124c08b84750962141c8a486a70a7e1b122aac5370aa912c60218537092612c42aac6d3164912c623a80390086045c24984b10156003c2aa44b1815631bc6ef800f18d5124e021803908ea12c43538e770e6e0f8c24986ad8a06433a29fcfc3103a2332258c039008611d435384b10a7d18ee2c48737124e3c5a2aac6a70d8a201c30e86ad1bbe31e49458c8489631a9c36288090fc61b9c80685890e6e260425887fe8a7f1b1440487d1223e3d7c63444cd8d8212ba08bc5eb1202045a09ad1c115e1045e09a84750072010c08b86a71cee124e4e48de1161104d623a80390086045c30a8503093a14cc26583e3092613342aa813525d1133635384cc892714cc24e84cb07c61a9c24984cd8a7e39dc58484f71ca9045e353911f0866045c30a86c5101213346418c77251631a2266c7e30d8231c44c044338a0e1dda08bc53d0be63fbc18e8d7904821a9c36288090fa23c5c8064043807210cc08b84cd05ce141c1058531021e37bc0db804302fa07742bec5071729133608b89af007210cc08b84cd041614c4a0e85070d4e11d45568aa7103a1b12266c117135e10cc08b80390a0e1a9c23a820b0a6250742be8539099a1b1440390af111a2ab2266c6c1041614c4a0e80db223e1a9c551863b14e9045e01c8379099a1a9c08b84750d8a201c85788090fc600e421985070e7220c41c48385108a47dc9b18a151cce272c214800f1ef22832418c433022e1ce4266861b0d3a236435384750d8a201c85788cd26c63f0a39cc901099b00e41bc84cc8e2f13c443b44cd8d4e045c23a86c5101210cc01c8717107a11d401c8433022e1a9c36288090e2e1ce428385311b3613341c286a70d8a201c857883116764d8c59b48318d4e1b1440390af10121f443ee883126c62d7a38bc7d1223e1c5a39cc11708ea10cc01c8739107620f64e488450d4e1b1440487d10fba37c22f9c61700f601dc2f9483b8d4e1b1440390af10121f8c3e88507041614c46cd857d0a72223448988311a063eac65948318d4e1b1440487d10fba4de239cc617022e11d42198039223e19c439c93150aa9204e34e88d901b5) (q (ReplayFast.packedGroup 6 0x1a8404180f900ae04241ba837b008621ec1d6839f07fa14c4994833127f614c40278e250fd6374a084c05701f20474205881280af03e41bd83750d4236d402b825902320d241d684d30d2e1a4434581090086053c43d893d2116108479f411981f20dec1ba86a10686010c08483ad09a623f408c410981f20dd402b804304b20ae46da85bb06f60ce414e828f1af20eb4269887b127a3cfc82d90691036089c86c405780ae042407c8375008636d41bc837b075a134c43d881d03e225a426f88d105cd015e07c808302120a5c35083490d2214c4994938100ae438a084c0f906ea0dec1a1810900861a841d684d31232046643d839f050e0882084c0f906ea0dec6da808306f20a742ee810902320d0c02185310d420eb4269887b073e17242e682471b4e103470988ad035e4b0422f81fa848f43e445684e083f70eb40fd887b127a22c420f8f3e83f70eb4123894903f5091e4588965070e22020cec641069105666768c3881f3020c07c82471e3a0dec1ba8343075a0ad2091c83b033903e607c83fd024605640418cf51446096430e82ad0692228c5f640f982460dd41d6837b06f2091c62980f902b207c413a837b06f2106c26f81f106ea25a417384b5261512fe61584b58bda30f2173c83d029a3d0a0f8c83b03e2422a13ac4f31811048e51182b90d420dd41bd837902b2091c1a3834318a60eb407c81230d760e7c2dd881d0442135c2e985d10546253418384b5289630f462085ed0c4a21b20cec91b135625b40ce892c83df20ec2f885ef178607ba123c3750085088644b881c82b305641108f1d010505661ba837b06f2020c14b81590442010c1a48331065e172426f840d0816091c1fe8815009e0b9c30e8bec848f134c07c83ad129a25a412382e704ea24f479f814d201d09d630e8cf504ea025401544b59222357a110c15901060dd41bd837909fe0d0c35083ad09a603e41cf88ac82b30a5c14e808306ea0dec1bc82211b6e134c1d680f9096a0ff42e48043127a3f6c8448f3f211a056412344b586922464173861d05c202548714221851e0a5c14e808306f20dec1ba834304420eb402182b590f60e7c48c90b0848f26a44d58625135908862dd86a102460eb426980f9073e171c2e685b10096010c110893d20b641a483d87171f2908861d684d301f20e7c2e385cd0b62012c9e781230fda50a449241f193460fa44c9408386f6020c1ba859e831707c448d408386f20dec1ba808305420a6c14a828d031608847178db5105601249fd422189a61bf4110834913ae091c0218830848f454411f874a8443011403685090086444c32a418b86ea0dec1bc808305420a6c14a818b075a1bf47be822106921a5c197840b008621ec43c802b0092134436e82e105cd08860c58f7d075a1bf4022834300da02bc05a915d0f961f120c5c21d09a60eb4405850901f2412c84882b520721502041c37b06ea0de43508083048e0eb425a811d1b6a20ac29a850f0cf2010c43d839f0dbe062ca3e861f1b22190411081bb037a3ccc9e681d50de508860489084831714d4350837b06ea0e7c36f83790d76143c4158db5023a16ec3f2862720ae3fac229845b22c20a44142941922a2062c110911311a233b425f44b586ea0dec25a89b08a8317b441f44b5848e0dec1ba8926848f020c1bd837506f20eb42698043185621ec61e85ed1319020e2dd837b06ea0de414e8297051e12d440c880b0a1218b419c83ad09a6091c0cc9043008621ec835907d20ba3d040418f9708b622c2123c3ad043a03e4835907d209641747a0822700660a9c3b091b10a821cc43898f97048e154493882b91fba05448a3877b202120664938df5103219e2493c533075a0b9c7f58927073d206648c8626896b0a742ee837506f60de425a880b0a120ff426985c9106207ee3648809075a22c4745881925de0fa44c881fb1a2112d614b8f7d096a26ec08e8df5105614d4717867927f6231c0488e2493770dec1ba89b189a6010c67d90aa896b0dd41bd84b49207240c54e44b589a62f5424784b493430a4c335499b94323d5c50e497392e628844bb41238246204a4cac04925ce01b22cfc64700860eb42cf4919808622fa25fc91910d903e65648e8b01f212fa4c8cb7307262f1a4c6c509101642422cfc87b0b3d03e607c800a90eb4c54a3b8875233d2606839905b05863e52481c38717ad23f605d80b90086193447e43998732240a47ec1a300fa01ec1d688fd10f633b24bdd3e1188125564aa8d23246d25ae12c8f9e92d33c3c20a8fda92c70ba41934961803a00a403e8b191d3525566978d271a5525367a284152119252e50d82da928311645f6459f8c0a000c6b544bf903221ec74589490bde0fa425f87b10ece1d5c40886c30cda167a49ec93d128234724a4c87b09e23a2a4a0c3e507d2340249ec3e707d233ba49dccfb199921e611c887883df34d468d921514a907b60f781ed191524d62ef89aa923341d483f82bf1f3107c64cd81f112d920ee48c883a859f010c167441ba1123d0420d9090924f010c43d4925a216117a48fc6d3196924662f885ef134119564058655187922c64588f40922f02cc4834913817a02c419349119ac618946ad490d8c462c4a485c877148510ee29e843b0ed1241ea2582d8920b205440e49039d1a346a46bc3e707d22ada1b1c4ff0ce2) (ReplayFast.packedGroup 6 0x429c151837d0bfe0d4409280f5101614241a080e71e263f5c7ec8fd50066089c259830481eb0d44157832f0c3647f46f58313001e157c85382a30bfe0df402284750d3a247c07a80e7055238cc3618809088609dc1c6890b147509de5a18877169903d602282af065e157c007835106fa0a94360827712f218d407a838d113227aa07ac0f5168109de022832f001e0abc2af82a50c360df41a8869d123e11d4364880908860d0c580863504ee2d0443b8b4a86a30d44157832f0c3647f46f58313001e157c85382a30bfe0dae02287fa86a30abc197861b23fa37ac189800f0abe429c15185ff066201141a0c2a506820a941a1c38d238618d44fb4341960218d45aa848d16690cc6189800f0c361a74753891f1baa4b443238f6485cf0b9c4e3432f808a1e22179c64f145d0b9e1c78a7285bf122c3ec848f2286339a167c4b71b010abe02291be838b252c0e280b3056d0aa639d909d09ea32f213fd0cb198213d44bf426f89e2450a130c3d70395097e8728e010e4d096639591f10551095e3688d7c839708cc6dd419d96ee2dcc0e5819d16fd093e368823b1e1508861d1943c8437236c27d85e8836b11d4137419d8852460a0c1c3a50321056e0ad83c88297086c1e4411fa28633ca041c617123901161bd836b06f201140c183750d42020c2528ee3023e052c1a185931cb614640ce414b810601141ba811f02960676284819c82970dd40228083023e157477181830a4e39cc6d9878d04420964313840d233d047e6c4942903be1fd2041c0450da2060c35d814b06ea1a8404181b5049e0d0c08f8221001e03e413f91b304ad047e022818302961a8424e810d023e396c45f86b4849f0dd40c18045010606d40a5822104b2003c1a4832f04c225ac12b41b59f6a1c3c2b28e7d0755020e02286d106ea36242a98fbf0fea07640588083068e06d4157940d0442144c0e282df0dba15fa0dac8431b11020e0228d8906ea1fd40f180b703be1b440c186a10106093c12f8341110a2162041c0451b120dd43fa80b703b2060c3f986211f7e4e940a586d10692102c9f78903001e144c0da84d3100a07ec61e85ed0105094e0278bec8107020c6318c7f0f6a32820c1c37b0305091e25292a48307091c0c182610a6e088412c896b0c3a20a46bc801b0052094c14e93f310263982123c14b03060984415811d0a1e04ec3d493e304b2091a13ac9950545099694993c90371095e4188004846b122c775419590ea51f40ca41fb927a32fa0fac2f706a1060e1b5804503063cf40c1823506d601141bc837b06ea3fe40ce81fb11da14220c1c14b06f608d412c836b008a07d41bc8275176a1d7c45f82570686060c1328c2b187a257c6198bfd1872305c60488c30bbe0bca132c3311b6a14d4712809127f5095e1bc827506f6052c1b5804503ea08d43af8259176a0d24717826501e630f44af8c2b1186095a159c11305450a0e25485c484cb0c5c13241838c2e22ec0c1880283f707d41b5864482270a0c239811283eb0dac02282b3046a07d414b829d03f609961df861703660b820fdc37b03f6181212bcc3317fa10cc60441fb86d60acc0fa8235053a011436881fb1c1107d611a82b3053a0a5c1b580450da20de435086b704ae09942ff86170d7a07d2132c37b0c0a0acc11a8257053a0a5c1b5804506f20dec70494470096026c05080b510a638ac284425786d6011435b83430da21a8424e92a504ae0efc13284c51b4e291a12bc10d023e1a841a1836b008a127495282571ee638f2159c29706d6011415982351176124c1a442b598320f5c2cb42b3852e0a741bd823506921a543028f731c12228c050428787563e4a13ac37b04c3052c1ba80f884af0dec302424786ea240a110c375044108d61ba837b0443052c481420f805608d406f84e683f706cc59241f3813207c606493ea83df028c00841ed8a0e366a0e5d3d916f106762ae86b7020a378c13841599312401a0a5c37506d6010a095c6a71e35048e2f89006808b0dd41bd80431206048c022866517c9048e022837b06ea010c43d8c3912060c5c45d82a5170630ac62086ab10461884896897a814b07b405281f3149d02964b681ed142501161bd8375008630f41ba804504c20dec095825702462ed4052829d100104ae1ba837b008631040228375075a0dec021887b0296191c2a381230c36056409591e5103e1f8c7ad85e7212a0a744c782a5266a30e20acc04317ad052e022837b06ea003c167412b80860e2452f41238086240a08cc1cb018503e64fe838917ad020e1c489fc808b0dec1ba80450b3d015e7a1841521150116041837906f60dd42dd805705421bf414d8295051a03e42988043008a06f41a483ad09a621ec107864100da0b64024811911a6104c4c04119a0da41fc82f87171f310116022806d015e444c14393b681f3015c14a829b06f21bf415080f902320674799411986ea0dec1bc805705420a6c14a828d008603e443d83ad18a61bf41a4833113ae08fc8898ddb0432051c6088123114e3f7c809814b209903e61ba837b06f2020c02b82a105360a5414686fd008a05b41a1806d015e02cc05880b5275e444c3e580f905c21b74084c3b90afd03e609582b3008621ec85893b72852495c0ac84d303de12fa02bc08301f21bdc02b837b06ea010c43d83ad073e042435d8d428213))) (q (ReplayFast.packedGroup 6 0x16c67df8bbc8a2708ac1be804505e60ebe8e284f509c10bce49984f515ed056602280f501ce38cc362880902b21c8a115c32f0572011407a83b701ce0bcc5cb86c3101e1d6c39183af071a29441158a52875f1b0c407875b16ba2c04115c6230b1629a42df85c304560622179c0f501ce0cbc1d782b9008a1b2440481591f7e1b24407875b10121f4402283b70a260e34179900689330cec24c42f3977a0bcc560878314590bce24582f28a271b2440390af101e1d6c40487e30fa22c0470d8bbd200e171c560887f025d0f163f18af5078a144a0acc7d10b620e3452e8159146116c65b28159166d0ebe02280e7170e01143648809088616c41c691c5075e27b22d8caf708860ebc57a42df863e0c343b880c281eb11d419080f50bf20cbc30b879706fa1bf466240f58642039c1978ef90f361e5c1be90a70dfa0a8c16f8e1f01ea1dbc014915a85bf0df41908e1f0c420b7c27485b10792160c1c8852d216a09fa2d8c2ef040a11fc70042df9c3e18845de86c305be0e4431342df90121f4402290b505be06542d846278c2e0c84a338217186a38b2305c63f0dd64bb49e5857e8877008c21d42678a4e099a0e9c52703a517a60138a70837f006c0df44a1894238621dcc6d3221624c400886d108fa159c36b83b88bcf011446f42d785ae3db21f7c2e907dd174e0228ada8b9b1a7c65541bf804206fa2dec7210b7917163e885c7071617122e3cb3b16d2262409a45c595b22ad44c48abe8b6301145b4804516762624595459f9f52408c6b44593837206f407094148acb4b54376454b9a8a354c2468cfc8a33306c1bccc29091a2fd20cac38d13fd046677f854b02310226296849f011206541bc410f8fa2043a270c38d1211133e70f862126ed12e63c187dd163912ce5978451a5ba40d21dfc7d116023ea42c487e30f060efc59343c58fc61fec1dfc6250c150ec61e082d884f30e2c13c43af87d612e478d42df9dda296213ccacb157e1fbc563410f87d6043a132c92f150e2afc56384f5025508b61f585a4831b1b0458f838b0319082e228841a83df476c7fa418180f201f428f40e780fe003c26740afa6ae163434e91f90bee0a0406a931d06e21b541fd93df097e02bc4b183c480ff138407386d1099e364c27084cf0c3607bc03f86c103020284349858f03ca146441983ae83031384267861b269e08b45f640e789c2039c03f86c101b6082c29a86470762186c6c9882d03ca0b7c968868d0d2200441a184c7077e1be491c8265030209e21d8c6c109c207bc06d84b285bf14d430d8d93105a4b4400892391ed20ec2105c0e70d8207bc27080db00fe011423a820b101614243648809088617ac30d882d26563f0c71f82df07c616dc28c86930b1e0eba2a0c6c12875082e1b8807e83df01fc270820b01ce19c447d8f1d0eea41641f99315021607bc0108ffc83df0fcc0f7831c8a33186c28c420b89c214c407380450bd6082c050868d1649082e41685312222082ca168e25045b024461d420b8416141c11690c88a3302842c88e3d01222fb2289d4ad16d1133e0738432838b012c0e24341893a140c267423d8a5a08f41a0450f871a27b2270c0e7055d0576349815d2919134e3148a66897f0fec1f9831c896f14d400c811b1c4912d629a92f0892714d41e381b9037a042c89b4451a82a027604e9298873f0e7c580441b842214c47c24305860a2c021c4c3c30022364a1bcc0891b650d46205802a84f309e49934331893a394c1ac833086833c743ba849d09fe0cc609883af0241067634e891e81cf0db403fc0e70d8201fc0ce80431f960de41988b8116e612345bc43319f960cc20cec07f01ce0d441a08379105a2e04007819d16f90d0607380430d82413c1bc879b0682036a1a8c0e700861a74298835107120de430d86df22064b4420d438981ce01fc022882d0f090de603f811f808a1e1203fc0e708ea1a7436086a706f2124c30d80430712047c29a8fcb22061b144048791001e157c8fe9245054a01fc1a183e308a212d431a84bf17ed12d625b8bf888a31a9c3628807215e30dc6188c15183e30fc3179034823f0e2402183b70926186c15c83790d4e011423a800f0abe4f148fe82a500fe13843a786c510121f8c25a811f0142161422886350026184426984291a7911465808d171c82301424d8c12823f003c15c847507c62024221879108a2047a270c2b7269e4cea228c63509a61144214848d1a65134e4578807215e23946848cf919d213b409744bf88a210a42458cc2823f345c25b811f19d512de3298cdf199112d65fd8be90912307a1c4c38909270de40218045278a124a259c045092740fc249838b1d6212345464493a66e2bea239c38b09162a32219c0450bd50efe557874086f3039c1bc84e90c66010a1bcc35101ce14c434e83790c3623641df804325a21b7c20dc0110f860c4c37c43bf86f20e2641680e686f3039c021821107120de21cfc38b15310e262989070870f084493f437b808a40fa1bcc0e7008608441db84750d4e1b0c4038787215e0d44022903f06f20cac1a9838b232a3ad40978a9886f32c04a0d8eb486a31d2407343438a6a02840ae944c86831d3c15b43059686506c5a342a9871a276213bc0cd05c103d610287fe811304c404440e7855e0edc02285990d820cbc15c861b23fa157c00783131bd6) (q (ReplayFast.packedGroup 6 0x1a9c121420b8fa23c5c580819f12b630120dac135000a004c055c0970a6e1874055418da85a119a009c18d076e0e7c0da8eb50932004a0dac083026a08240c380050c2a020c09a839f0a6e082c5de86c310120aa4979418d836a0e7c81f818d07224d0475a418d810606340da903f073e1b243c786251d6906d609a8005010606d4105c6150a6e1b041be85f9031a142477a8ef30dbd06d6002861506420f242aa940925bd061e36084ef07161df427a84fb1679020e0028083026a464c2a685570ab20b7c92a8fbd011a4a62041c135000a14dc04180970c3a0844055c37d285e47f2041c083076e02ac1c58a9900262a7a055c1350b32020c1088aef1602310c1824083826a001410885710c2a0c8496f836524a900160558005026a0df427486330b32086a002c0ab010604d40da818717e616645fd848f000906d605580830d9220240da822b091a20243e8859904163072115c7d10b3230dc105c783000906d609a81878a62084483840ab830e2ffc0418187187e12340558c23030f061c0da8599091e401a0dac08317f6061c2cc83c4830f02ac5f980830156307c60e886310121f8c351946e815702ac09a811989fe18ca055c13501560c4c92a837d023105663819159036d04662cc9007072204d48c9853921ce09fc36488091f0e302a055c0830b32187c09a80ab1b5640a48c993710022079c8a0820a815704d477f91930a7202ac18f830d0836056428b8119013902ae09a837d24aa48ac055415983c23cda04ec41b013a44da055c1590455020e2cc8083026a061c7238535000a0dac05584e9083102ae3c286a70d8620243e880ab07160efc13c40ab96021e0c57a40838966185c0c38083026a06d43b8837d0d821664002880b01561a9c36188090fa212e415e8f170482483418742bd8d82202c361880908861f4415e83e91e36405c4c240ab8b3202aa259c5990d82061c0da837d000a202c28484b30bf21e1435386c310121f4425c838b11ae3ea413c44b98fa22c0425c8f87165912ce2cc83fd218e42620dac135036a061a13ccad313122af20dac32124aa14c430587f2830f06d409a8321030e089430b8657242600442aa92390df212cc32841879d6a16640c3900710c620243e8827907162a641dfc783151909e657d848915e9061e09a837d064206d492a82790cae061c37c91410aaa01b4a0482f18bf20e7213cc1b5026a0c8492a8eff064a106c0ef85d5041506d60da8617063619ac2fc8e1f052e11fc054879a84cb0a5c0bb41b586fa09e41328599200e1b0440586a30b3206d4863873684f304d41be83210a623bfc92a8279064a155420d81df0416030c17a82f1077e17e42a48866877f2ef41df4279826a0c8492a83911daa439a132c27904c90efe2cc85c504fe4762121cbaf09ee2e7a0cacafb09da2bda09ac045237e04d40c4c5ef0b32401a09ac045026a090c299869f03121e2430e9103032a2c1a154c62104d5090e12192010312166415491c519720652121d2010b320efc57b86a712a22c1c0c4c04503120cbc431880f026a18746e587fb0c3a0c6c2674189808a4802009c86310121f4478b85890fc62a6c536936d0026090c0c4449990c620243e8838b1602162478b8b030d46189430643bf85522b8a09ac599008a04d2137c3e904dd04d61df81350a1d0efe57a813588ea0efc1c684990112090425e86c510121f442d283e7026912f63538ae2896717e40bb43bf88ea022412084b305521a9c1df44b388ea26fc353808904820efe1df86c4893302241208863077f20243e885a507ce401a0e2c1c517d90ebe1f584bc811301148df80e701120b9a10dd03d000902261be80450112086c8e684fb09c224ca10dc4750436011407380050d92480440485890fa236f42878af486d70c842fc863885cf01145c3421b843601140738b868437086c1b584f701ce0b9c1b7900685cf086c1b584fb09c20b9a1b5c2e70112472a173c21b008a0b9c27b8af285cf011404491cc843711d410d819504360114583421b81120b9c1c689f3043627b4246836a84370224173838d13e60e2c7c48807215e086c19084991372185c112845114510b9e0228af505ce3e244048045077d0b9e7c48807215e086c0228089064212641738b310c2e0eba24cc0450112039c1b691cd078b122480343af844a12ca10dc37d043509965ad8b470fde2cea10dc36d08ea0994044838d13e61b0410d804501ce1b244048443075e3eec51b8a2b241e0f944cd43af8d8202241c6821b13e6039c1c683af144e122450c43af8d92202433a8f871335099623a804515de011404480e704ca2d4c59984891641099602282648257260c4c583e512ed048e822897281eb3a446e9408986da011409580f501ce02244fa812316bd04ae04480e7211d0226095808901ce2702095c37d025509961798af71e362bd2095c04501ce2e1c132838d05520ebc8e2812b13d909960228af512663cc457b422b928a2d1c7988b3a82b30e2c132408984560df402280e702b2144c04485b10d8a20243f183c5071a12645298a5114564d845204499871a16c436288090fa2201c29684e90b7e126478b45bf94b61b947dc43c582b2144c2d886c510121f8c073804506fa022458083c516ba2ccc9b08b48878b144c0228b0102b203d42d886c510123efc2c483c50e6d) (ReplayFast.packedGroup 6 0xa4c14c4169836a35cc97481690b3207ec04f82410af6149429886dd0b020bd40eb92c7287e0e3452241d78f621d5c2d285dd0cd6492c18d82aa836b05a404f82410af614946b992e9169e2ce45a281b5093609e45804169813e15ec298816916c227541c7825d14f106d66b9857b0a620bd42c041698af614c40b4857b0a6235cc963857b0a6206d41c68a24836b4ba42bd81b50a620f941c68a32836b027c2bd85311ae6160492592c705560e3410a81771236289409288930b5a16d20b4c38d14ad03fe8ad86b3004e129c273816903ae0d840a3409f8af61b7404f85ff26aa47e4507409f836a1984a22857b0a624ba42c081b5062e027c3308d7307fa14940fd847f221a03fc4708203024a224c7f28fe30896107465842f59126085492541b58af61b7433586030af61b74335853125d216048ad801d036a15ec36e82e10af614c415540ff802e007c42688e9110e23ac09480ff089506262a6861d0a5e1a0433d851d1d461bc40ef82f50312023c8ea927f019e0b720b7c02f02de1c7c0424517898e50b21d5c427075509ae1358b608a27006ca42450f8d82058c0028382813b02743c442a9855229e2277c11b21510aae155930289db1a74267c6d121a5130629a865e860b0c4c12e830483d307a47bb44bd8b1a17dc88780e6897311d49b642398f7e08e225ac301075225d4061426984d2095401544b38d0e1a549e140e9846203a2031c7b300c5031e06392ce893306f40dc80e128f1094e02a825288cf0914233441b8d3a106a233c04515d9115e23a86c4884f07640ed91d2872726744a7839312cd015e02b842108263cfa187c1bd061e06ea20dc619216d01fe03f83f5291d0fbe189825d1af10f3e735807e878b022412b43bf8a5a15fa1b5c61b1c7a16a48244325a86600ac13484c0863f1e2c815430f83aa1212186c8f305b10c166bc80e685ef484458240f1866a03c2178c5a702b90af63148d5c855745dc96d42a9958a03fc4de42838a6a046c53b948c84fb0fa45964279a4a20eba139c4271ae109ae5b585df16cd095e582838d13f90936582838b1539090e652838516d508ae49d8d4f0b46338a10dc23b1295082e9198b0081e312a407841f580f601dc16e41b5818e026a0cfc6910d06430a0cac091096d06262978fad0f4e030a0c3c07b11f105fe201881326f9056e00280428233025c29b8ec103720384a1691b28223363457f40ab849a096c5c288f2811b13b49438194800b01140c48004805b1adc0fa40138ac24f02002c135000a004c34f802d198e025c30e80ab011a0844753815b15660442055c09704ca1e5a046c135000a14dc009869f005a3bc410d8809011a0f8c3e88fa9026a001429b80130d3e00b430e8097015606ec0bf827d0dbd02ae079861d012e2c04936819e811b04d400291b3005b04d40468211005a086c40487d101560f8c7d4839e8157001400990c1011a04d40d780050a6e119c0098135000a14dc046849d099606bc0d2811b02161dc434f86d501564e548ed840d09b2216c22f40ab826a02340028013093a3a44055408d802604d408c808c82234eec0888187053a232a0c3d3bb073a0446537806c811b00b40098005026a0234088911f02b61f8419287df00da0bc2088c02d043604441c88eb5093242d41cf86251535023609a8013000a447c0ad87e1005a061c1f1808d0c2a0c943ef902900da2acc1ce829d001a507a046c08d2176086a0c3c02d026a004c002911f02b61f840c383250fbe01b4190922f0791061e009849d026a001429b84cb0b32447c0ad802d0d3e1b0430281b50aaa1fe40c3806d073a225c8ed840e836b00b45de8135000a14dc0098d9702221b0a0c3c6870d2a1a342aa87da82b7046c9be4111873e3ad424c8a9b0c4a1e3a046d0231f52167c24c8ad2805b001409a802d04223dbc8c9927f0ab24a62016c13500261a7c00287710a6e095c36886c10b3200b4104820d011a1adc24e918b0de21f942e982f7044218141f740ab88be06bc8a7408d826a00b4106877101070eec992402d800a04d4009869f0a6e095c01683c90d6e462ca3682e91f8a190c16f402d826a004c00286370b320e8c1d2802d200e020c175903d1f7a37f4364808d101245443f1810b1f6e518c3fe84250c424eb41cf4083893a18dc1d283a31ff202ac041941502164542055c3bb1bf9020e29b845b261100b629b8111096a06dc22d9437229d004e09a8005002600b429b861d008e3b447868273015500b60418135005a08240c381eb0026056c35b86f10a7206d43538784836b1f24759415b878600b2049c5610c863eca016c0930782004c04983a5026a001429b837d005a1b640ad808d08ae3ef40da81350b3208ac8599003041508ae2cc9415079e082e1758282836b023497683a30ed1056e29b837d25da0e948a881b901c251e4a169137036a056a016c0830d82202c09a80050026024c9768537008e020c0ac86d10dbe00b404686c91012082c310826b073d082e2b186ec805b14dc1db81990d8245440dc80e128f2049c016850911ba369471082ab1cb1024e0098083026a00142cc83c9053a0df414d820b01261b0480385091209082e1e4837d0a6e45440dc80e1285a51b416f9137036b10e422f4013826a00140418013036a082430e809723fa090410d820b1011086e43186c90d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x64012820f08fa0a041b381e71f8e43e415186f3135d126602286d121ae46fa248c6c910221db42b983be88f30cfc81380fd033911de00288c488c304c472b814788c251f460c8146875f04fc33983ae88cf0ff4201804f0271051e0a393fc88c3127489a8e56826304c4092840f280e12744274147803200749f6814688b33f3416c42138426269c66d899e884f109c3a544538c2e180c95c444f960211d478b443da4ee2d82188c671087a00ee84f803b0822113c20a90a31eaa0a6c26f84d9052a421c80c90a520ce016c0e8846d062110f684f8953089e32c4656856f09f6429426c90a281f7011407d819c870701141c1419d92be011421e819d12b111363bf8cd1074e030a225c1630d8910f64af804512660e2c42f84e1060a2482005c43d0d3614bc30e9445220615b41b9837f0542002c5c5443d870a0dfc49144398ea617020b4c6d302d107260768336830b07240c240138a52004a0dfc025037d10de1ed847725861f02214c5d90bcd02be00780ae883b365c40540a184ba0284073441b82c6218a1fcc5ff28661d8c716874287e317fc0bb43e5a41a0b6436e85bd1ded0f7634e901a877f0f7461083e505e3011457d838d13e60efc5e683051d6501fe1ee8c2107ca22a40228afb07f20fc41b0807f05e2472a1fcc00f07eb011475943f184ba3ac21f2c04515f64a1c1ee8c21008a306c1b683e487df03f44f443e595f6001494343dd86fe2f341dfc045070a2bea1c3c6290bca4c620c4d3070cb903d624f85270a42114c133409381ea01142a680930312027c021418987ba011407a8093249503d655d80f48307058c1358183031230ca1b5c16305ed06464968a7901fa2b120c4c0fd0425060e0b18d248127024c93f8211065d024e2a685250306024c7c64183870e060c29281891de1060e292854d06d6060c28d843f004e153c0c841838d1212b40c186f086d7153429294730a3e159425590b9130d09b61368a8486c3393c07343018dfa05b40dc42d19bce3fc2149c6010f4506760ce800510bd06761b6885e81f70dfc42f404d8c260674026409f9f4a46fa026c5ff0099026607d8938809b51140268361013e02647d3836b009a011430986630cd60a4c180809f01323e9c1b0857f0a5a224c09282d1077e2ca2149c61325a24c5414943bf9fce1084788436b808a0dac1df864f08520e3459c43bf871a2d3a1b5ca65148a10a45194361809a039c12e82d10d3a184c23a839d27760cba180c5070132027c2c042d18bfe0264026809f0c2626842d993550b1e01241df83fe8133508c180855301b624041b0404d8bfe027c026927f0a5e4fd42b88f1f0c26128a026c30101b601349ab861305a207c405083f901310b46026809f0ae2184c9ab852f08c611e42ff924e809b027c2b8852f0c261a7448f86df086e0034168804d0cd5027e2ff86130cd60a4430980450bfe4b6404f8e8486c3011419089ae813f15e42ba809e860317f4a2241f38d3a1242026c6150b5a17d49c6804d03e509b62338bb684431284388414b8a6e18740a54217842e081411083010185057684b83f504da0572192c89315990bd637e849881ff011c07f42e986da056a167cb0108ea1cda155c6150ccd09ae230826a8533158c4674279a13e3e8422690a080d702cc174806a84d30e2c4404223808a0482109c213297a268a109c5e1126902163948084840f01140924203888e02220ebce071c0a1b7a0a5c0971a3103fe12e80e681f335e43248f7681431a7430d800d04ba0284a47943312821b7a050c047001a028407c841b01fd03e6023814b0c0203e20a5c0a10b22180412e800f001a011c30d841b0e1a07941b580ff008620cc2f440ff8b220c4c2af940d056e0df40a540a184ba003430d869d014203fc0eb41fd829a0b3a0ebc6df08b20b820e0c00d083503fe1898047055d003630d868f0da21a1434686910da6003c480825d293e191c07f818d002200340cfc29d05c1063614e86f88207070421a40478c361a7429b80970206430c862819f008e1a34559825d01fd040e30d818d03fa081c081825d0a6e025c0dd8f231bf235e475f84391c162fb2081c18d0c3646cc1f885371e32040c1348d79053a0c920dac25d17d906360c68029004e0074069418d808a09740c68025012e1a744fd90d2831b025c30d8f23036a478429b81d7087246cc1fa90f7031a382c0dd41d78c361a7437f8222836b1a7426783ef279a025c34e90c327ee1f2a0b4d297227103fe34e85b70daa1a62063c57b195e160436b80ff21b9027e2bd853125d2160404f8089018e06d40b4827905ea00040eb8fe3089e0a620ebc2f50556075c3308279036a05a42c092e90af614c404f8089018e149436e8d732426112c65488d509ea25c410a82030426010c061863d25c10bd62c0857b0a624ba404f80891ae61e52155c279036a05a42c092e90af614c404f8089018e35cc23d82990f2a112a14cca171635075e974857b0a62027c0eb8088852711ec7e0843d204a00a400e882684f34ba42bd8531013e02246b98055187506d62bd86dd0a624ba404f8089036a35cc13c83fd00aa16b44464279a5d215ec36e8531013e02240da8297103905a66b9857b0b0214c413c89c5163a05a449b42798a623d842988bb102d30854584409f813e05a4301857b03af1b74148866a836b) (q (ReplayFast.packedGroup 6 0x94006837300463064028803504a6035a028c6bf0d3e0ad47d7404ba91a01a201dc0251e3a00341b980230d7e127434f8003006a3ebc15a948d011208aa01ac49d0daa1b5c1ce84d10092081a012c0450d3e127435f8023001a009436a8faf00760dcc01a804b21f20b5a025c617047100ee6d3823703f2165a01ac49d0d7e008c1b9800d004a1b5430e86171f5e0d8c36e869f1b4e3fc426584df006e231c01a92b506960ae41b3803b0b2a08ec289840f1ff6181400182d9033202fc14d8493090a015c02584af0eee10544228100809741541888fa0807700ec09c810b00d100d634f8da7003600d408d804b0b2e02240fc8367249600eea0683b0804b0254029802500a2081c00480d300463ebc0068597081a127434f81e50056042c07086bf0076127429984f908ba13641ae40d380a2008c0128faf00a61a7c2ca9009148d015e79d8f390e8a0962029c023004a1afc020c69f1b4d0096028820700120d2c22085cb085e010402d802500520f2c5f6923b235a10ac3e980d90e7a1bec1138229088a49bc26d4025804a1b4c7fd910b002248841ad803d0a85009621786d3069616ec885801106b6488c222842b044e26da004c1e5001a008c24e84c710e60f4c29c847d280e100401286d10da60ee4a05800905b60bb42b381e704bd009624e869f1f5e092438e802480a3079400680230d7e127434f814300ae014c06983d7080200ac11d8df9008a0142069c6d32216034a01dc03b0389035e0e6800281a7487c00840af878e121202bc057093a137c7ff405780ae025600d804b17d901a6044924a80af050c111400d8046186c0068faf0b1e09740f2805702860c7425f85b900d2012c14e94a080d3003412e861b03ca015c0a184bf09be395a02bc023001a3ebc12e8591093a07cc1b987f709fe01a472e83cf00ae50343a1822a80af008c30d800d1f5e015c12e809507f6081c2d384b319890256011849d001a07cc12e8069079e398c30d81e506e60d0c1b6924a80d3008c0068faf0fee131459240578282140c3fb4051804a048201dc01b0435008e34a809513a20dcc1b8816f012a19c4011833506660cb402887e70a6a046c972802b083a06d4148803b017a102c1b680571c8e01a430b913701d60dac0a940578046014429a816f02360ccc19a832d0fce00ac0da836d0816090404a8671083a03cc194800301a609dc17b403b804601440da82910076022c14a80d08077008c028853502de046c199832d0fce06d404a92e500ae19c4348869f174e0ccc19a832d0fce00ac21d806d0522200c0dc82dd01ae44dc0ee86170812102c18f823f06da000c71f883d1f86217c057803a836b05bc028811b06660cd419680230fce00ac02b86bf093a1a7c0e6820b06260c1c18a843b0369082e348820b0dfa245c036420b86ae0a8a0e6c617062e081c66241b580a21a7c348849d0a6a05bc08d8333066a0cb401187e70056015c0da8dab06ae0b5a0dac6bf0d220cb419a81b91f6e44dc20580bd00060bdc48382f91f8623341c393191b1a082a028c16f065a0cd41998121068a01441e2416f812a0cb424e948d0315015e04a833506660cb434886bf093a1a7c1b8829700ae0144860814f0241015e14e8297030e0db419980570c2e222c16d415385ee1b24407875b201a233471f86a302a6363492c862f0ad1054e57d8b0109124ddc3178b3480af0cb4199860508164f9402b88c7032a46fa04ac09506660cd40b7807702a505be04a83350666054c0da8333066a05bc0e6890e836b0ccc30d81b4839b1274299861d1e3208820b7c3330046131c26181bd09d21404196816f048209741968257065a058c5c39383240105be5f6861d078902560118333065a01440298055009e094c02b86dd0a0206f41e240238666008c0b78051893a187404a813b00a22fb20b7c3330046015c0b7804f039a231c25b41cd8666008c0b7805500ae140419683c482df008c3ba833300ae14041968503093a05bc10784d082df14d41b6821c80af007400b849d06b21b7429a82530682395c1a281c480470cd43488f8b0046015c27f86710a5a12fc20c405786660cd4011802b07961a447c5832d06da087c36e86170c36029c10e93cd0332130420c90df00ae24540ed853d03aa08fc1a88e9b07a61cfc0018605039a05bc7e188cd0c4a48fc1c2820a82df3d548238fa1214209e40b790a48077185c30d86050dba00ea02bc33300460db410f86dd014e087435f861b0d223e2c901841921be13041aa861710064f3419a802b03d6380424282d9052e102c3258f93118e00ee19684e9000638fc19a8e2509c60d5402b833100763e82198c32d0a8e23343718490863f0cd419986bf0dda0d44325421f86da008c3488f8b1b5608741ca821f1c96200c3f4831e8473181416b402380460db411c402380461a447c58f1d0ce214b45928ff084ef1b244048781067e1ba2107c05102360f12103c6fd04ee01b20c5c36d237d04e6015932b024102be0a88738814b02940c5402586e200942638206804b0db4057802502860cd435f9284804b0dc405786bf0bd200647968045024a007c01384a9004a083c23e833503ce3f1c0f985d31f1651f2057c371008a049426384c906620db4057947d093e0a6c37e8139135d127e19a8045024a1a7c19881430d7e12a4013836d003e) (ReplayFast.packedGroup 6 0x6dc1339315007a0e2439f8050802b447c01480090706127401a8fff07a6002401a9245004612747ff802d023a042c141869f00560054397823b029e157c1684015805a14d400a8b25038e40ca00ac03b093a008c141810b001200d4922802b1ffe00a400a81610049005601d849d00460a0c0858035248a00ac7ff8029002a07fc012c0eb183209540204015893a008c141810b006a49140158fff002a074c7f780f5012e0c240124015893a008c141810b006a49140158fff005a012c2cd8014809712740118283021600d4922802b1ffe00b48788015802a364c60c403b805a195a01ac4ff005a00a40108009006a0eb432b804b0c3a186c115800506f201fa01ac4c70a6a447c011849d050600ec016811d021600a4004869f007a195c18983c9035e4914029803508b21374241872e80a7002424e869f0d763e3c19b91db04760c32025c02d00461274141811d0216014c02b83130095015e922915c80a7491401686570a6a131c0118d6f093a0a0c08e810b0052002434f803509ba120c015872f046e4a82025c009093a1a7c35d87c5066e08c477d403da23e00a40048382807705b403680c5037100b6011911f0a6a002424e802d098e00b418085cb08561b4c0cc84df09b2442c382842f0f3a06143a88081079900b678186d30d0a442c008914111921f1c27383b91a7643aa014c0210012127434f837f00521a441d687a3086e0042014c5350059008e29a8023035606940149317156600b201acbe10c0900a688f80090706008c0d58313023a042c03c8035061a0b7401486d503920f4c24e869f28563ffa01ad11f00120e0c0118313034a008470683c8804700d401d8027007a089418d8022807b1274a46803b07e61ea401a853526f63c74004884104560014505403b893a523429a937b1e3a00ec01e84011e4e0974020c0e7045500f6004803500760c4c24e948d272e13a429a937b1e3a006c04892f507f601240ca81bd06160b640f582b70182116499085dd0a3614e4115815b0d9220443b68573183500ee01a8313093a1f9404b861d00f200840048f77004a3834015818f1f164a6c0084035801214d49bd911f0705008636880090042140486e8f8b005a14d4300850121ba1adc02283810bf61182016cf8b164a197a010c6d1006a3e2c010808904ba002401a802102b60b9a010c6d1001200d40218f8b1e7a00b40ca8020805b002401a80430da2364c7238f8b1e7a18dc169802d0fc200ea016c15b1f7e401c02181eb041a07fc01688ef0912238a016c15b1f7e401c02186b7053234542a5802d1b8214e474082351a91008601086d11b26447c72386b700120c4c0c3803b041a07fc14c806d1a2a181415940218da2364c7c586b7093a1a7c010823304763064a4683130dce00ee34f85351de20f7435b80450da2002424e83c9032a3d9ca46810b004635bc0414035806a1a7c29a8ef11f7e391c115402d818200b201ac04504ad009693e82e0804750c47d1400d800a2e1a004c36d00760094004800d06e6008c35f849d0d3e0a5c01e82910082098436a80351566000c22a93c6808300241b9800d004a011414b8041009600d2020c03b0a6a1afc011800906e20a5c01e80450fce0104055403d804a0024006837300461afc24e869f00a6098436a8035052200f2029c03b0a6a0dc400480230d7e127434f8671291a1efc90193cd035e02ac148805321de369a029cff507c207a44b0404b82c630cc21e85e31eb100ee1b683710d3e127435f8023001a0024012837300763ebc1ef81ca807b19ac001403b808a08f410e8295052e10d401a8163014900d614a839c804b002412d80251f161274011869f004a3b3c35f800906e200341b99033080200d4268841d00761cbc111836d040100ee0068023004a3ebc2c2800904820dcc086810b06da492c0b18709139d00d61b88535006a088c086818a806b1274011869f004a3b3c35f85270a6a0024119803500ee4b3c01580b122e603c201ac0090dba1274011869f004a3b3c14086bf04660a440fa8f21007600aa012c6d30012102c206910b28160a541ad874c801300d400480250a06447c01186bf093a1a7c72b84cb022a1b7436b81e51296369c11d8106806b00240128e4b08fa140c0a0800d0046127460c947d121e0f4c05381070056501c36e85cd009e01243ea82e10fe205f2004c0250a06050424e861d0d5a344c1fb8171001100961b6804b006a00341b98023004a0d2478e849d0d3e00f436a86dd0c3a3b3c2688401009e0a04503830f00d100f624e8025007a0dcca46802306924304034403d806a009478e8373007a14cc29a8089022e08aa01ec04b11ea003434f80530dfa115436f803d06b60042029c00d0d3e1b7c36989fb1832442c231404b806a0094006849d00961b5436b84d1033e0d2c02986d108aa0044051818d220e08fa029c6d505720edc18982db05c249bc37e84450882150c8c490f480a32774a46404b806a008c24e869f21f100ee35f8143281a0d9a01ac023004a00341b986bf093a1a7c01a86050c2e0c5c16d82e10096093c01d404b8dae13441b68455002244c40c6403b8d7e127434f8faf0476165c00e83d70f5252340f8809a806b00ec7c58025093a00ec09d800d06e6035c01a403b804600941a48373093a00ec028861702aa012a028c03b0c2e))) (q (ReplayFast.packedGroup 6 0x2c04352847502b6161c01a88070e020cec85e407d9a8218a469f407b80f601f405c80bb03463abc774864b1dfa182445b407f85360a7436c8663064202d414e80d100fe265c191844d0db211fc92740d9852239fa068c321016a265c0b1829d1996022e6d6808b00e502d61908371062e1a6c35080431555022e50784151db901fe18b869d0d361a840d1886f10d239fa03cc6d903ca12ea039c07906fe01ca03cc0451c7d01ce022807900e6391203cc0790b3208ba039c07f00f22fac0ad803510121f4423a8be71f521a8c3f180450dea18ec00a807280ff01e45f5815b006a20243e8847517ce1a8c3f180450dea18ec00a807e80f301147228beb008a1bd407f8be2809b01e404580ff009a056c009809d808a4032046c04500ad013602680ff01150136045804d0026011404e808c812713c406c408da40a3f0c0468092813b022c0268013008a3c541df900d02c648143f780568127058c902900d136a19d41f191b300af2bd41c28bc6809b013403c853100261b040f68382809b013403c808b008a027404983a900ae12d41dd8e2a813b14c46c293a28117004c219404d80f201dc04583a707521adc424804d012601142f993bc811701141e883d500f3004c15740778086004e03b80a100ee011400984ed0f11004e03c8013008a022c05a80bf0139022e03b8079009a38ac03b858d011601e407386b70bee0cbc14291930dd6176a045c07700f20134045877101ce1adc02286ef01a2085c99840d18a7e49543c4408b826601e6022878906fa1adc03b80e704a2098c03c83a125da034412093c50115034634e80450da218dc29a90a90b5e16ac26893cf27a5022e23a804511ba1b2440486e90f021b0423c832b0f0901e603b80e704a21adc37893310a720df40f5924500f218dc29a85af217e14d426c84ef099501e623a88dd205a0bc203bc077074a51b203bc36d000a03c407a836d000a03a4009804500ee11d404581eb0412083403c918b0d6e1bc429c8ad7002a40b447780d109023dda068cafb1a6233dc4cc8d470ee63002045c8f100ef03a41b6807704120114002801301a200540744079802a11da03bc0f506da00140748077011602d403c80970a3238c470f40d196f62bf46078c0312b21a9c932407981d2004c2c983130dba0e8c79091a105c101de03c80771dce06e2045c0e900260c24992808b01a20a541f240f581d2004c77f821101ea04048c9855706123e041e44101874a464207ac36d01e903e6913846681e7001417340e9808a0db400640138aba1adc07c8101002611d47d2800501d2011437886ed170e14ac0828f2b01e5041623d855a81e714ac00280e901264c94106808b11ce03cc1df8b7b17ea1a9c19586c510121e0419f848d04821e5c61440138a523bc40c0801281f304047d2800501d2011443e81050a523bc4009c6810cf6004c28e86f10dda4c9418c8ecb01f24752082cfa5000a01140748f3d170d04060748fa501eb0014078c045076903a6074869d1d921ff47c883a501ea03c429484ed05f6163441a40f5a8c63b5c6ed8037048d03c635b869d008a1b440f7898681d31a740228ec90ffa04142ae87bb01e2039c7e080e9048d03c627684b081d71c3407340e181d60c8407040eb8bfa101a070c3f90865037629d83be81af123c600409f960225f43c44035806a027c7df816310c601140048eb4813f00d400483f502c61b2427b80350012011437a403582c61b2401a836d008a150201ac0d70aa601140b186c909d200d404f40d989ee300206bc1630d92218c1b8827e801f003c09740d3801e51a2063c00f0ec9031600790308167003c9a340ab801e1252053c00f1fed028e00787348137003c8aa4095801e0c0a041c00f22ad01fe5ed810f17b901d62b88d3b055501ce14f83e704f901c60ef81e123a501be2828553018e1fca034c04515f101460288af880af02cc05a93bc80a703f433b405187162a42025c04b05860b1c750404b9cd20afc7364041a166049201ec0dd068e2f0201ac5311b3500b612e87888053116c77b81bd01c2145a007c041070a003c0148895006a001444886a7005a115a007c045001e00f444180290142219201ed3c51129003e014802d007a112c36285f1200e00a4016803d0d8a17c42f288af008a21c40078856807b00a43538889112a00a40b186a30cde00f4038807500e6230445288b5231a3e9431085390f72145201ec04510d600a444a803d000a22ac01480a1232900f60168029083623047648894805b2254016803d101222ac3f18e1b116900f6404803d07e222e201ec03d0d3a1edc0388075117221444608613009a0efc28888a50dfe0e3c41b403d80960114958861b0f6e01c403a8637105a228470888a4805b225401a8029000a22ac014800500960ae4404805110c20104955802d007901463f1807500e6183c30893351c6e19cc4578621118200a400287b700e201d40228fb30a721454452886b115620b4955404b90a20e2c020c04510d500d61b68894805b00d4016403d8d3a011c9dd889d007712341df4029805201148cb886a806b01d403780730da646b401d8dcf006a375a01dd1ad231e1b4c04b921b281a0adc00880c11d3500d694d8168805b469c8d6402986fe22f2012c0452409008e17480450f5900560118535002a06ec04b849d291a) (q (ReplayFast.packedGroup 6 0x1a7434d869f0546181402a8e751cf20f4c41c81f709b2137c4098dc51d0639ec7078ded08de07442a240558b76107c20a90010ec246c48ba91ff0e2649c402a8ed90b92137c76f84d91c3a11bc0538eda80ab1a7434f83fd088e021c0a4869f0d421a7416688390002376426f814d1b7100c601980170d3a1a6c34f8d951d1200c438991b100e610542108eb71d86205c302947b1cd900f634e869b0d3e34b468e4031802e1a7434f86a117523adc02a8dc30f32019c9488e6d1ba200c40a48df7007a4a3409280970809015600b8ba91d6e1a7434f841f1d7a0f4c41c88131bee018c26f814d1c2d00ce02a828500660ae4392828f00f6016600b8ec31cfe0aec7574033851e0a1400b806b00aa1b6402c83b706da429c16d80791d8639fc757803304520bf43bc8add0eba2ea41258edd000a250c05d4059851e0a1400b806b00aa1a7434d869f0db21a8403f90a7203a0dc41af805904d611d403c818304260b84052865b011632946f68e71077a125c0d78e48814b005c34f8df71c2e125c0d781511ca1022e3de871b0e0e196c17f4059802e01647618ed31c4e073c063808b1df901fe1478285002e015436c82db00f23b0c73f8eaf01163a4477e834f1dd101e634e869b08ea280a00fc69d0d361a8400f8c9480d70a1402a828f1b5a11d434d869d002e365432d8d5f11fe1a8413586d91b1601e49cf824505c20b6c42390a71b4240741af846b1b3235fc0e7809a80ab01fc02a806b0b9e175c77e80a5050a39fa052c6590d3a1a7c05284151dba0ff441c8447127e3772052c0330cb20b14805406b80aa01aa03fc055002e173c7614055802e015403e8d9480ab015403ec42100e5015634e869f0cb601cc2098d9d07fa20e440a84471aee015449f8d8a80f3362c2ce8d9c8097005c0258dd11b8a0aec6e6406b851e36b2017c0730d3e024c6a5401f848a2c5a00bc01706da0a24017840d002e0b7c00b837d002e007c035820500fa0a7414d80171b5a3a6472f84df0782389c3d08ed280d71a6c34f880b0169007e14d869b0d3e01cc00f880b0a1210846d2401f802e1b6c10293e6802f1a8400b83170bd5005e14e801f005e12ec489806b064e033486a80170db61b640398997029201e472f8dad01b2107c9388ef30e26137c0b991bb1c4e44540eb407980e61a84553869d0d3617b42f8938a80d719fc33d80c100d5007e00b869b070600bc00f8017261a01e40f381e30cf61a04273829d03be07643d2807f00e61b6c34e869b0536388c0b984211b06361c6d48d7b0ade066c527929f149101fe0a486db0db2397c7218e27116643fc14d81730e3236b42a881d680f30c1c37982eb0765007e017867f053a0a2414893b700f21034379946d047d005e00b8145017e02dc01786db0cf61a0c34d869f0d020a041b894af0fe2079c273857f0a11005e017867f0cf6005c05c80c1053a01aa00bc07f005e1b6c34f86d90d4217e4206837111c2005c00f81a3296e4e8c09481d680ff00bc36d869f0d4201fc067837104324e8c20680c280ff1a6c34f837100e601fc0b180a5012602d6284829d1de5029636d810880ff0dc436d869b0d3e01fc28484d90afd01fe36d858300e600bc34e869b0d3e202c115829d0536396420580a502fe2072017c69d0d3601fc302802e80fb1b6ca5f91a280831a7434f88c5004624a2017c07f0d3a1a6c350802f00fa010413583130716280a020c07d005e1b6c34e869b0d3e1b6435083c1078e3b4c72f831306da0364144829b06fa09b474c8dad033a0d340ab8e2703ae037ca0b804080fb02d403f802f00fa02ee34d86470a8e3bf205ac07f0d3a1a6c05a87f300060a6c04540b58d3601fc01786a104861a6c01786a116b20216247807280fb01fc03dc69d0d36000a017c69f009a01fc34e86a108ea191c77e8955005e0b241718e7f00f601f40ad834b006a20243e887e308460214580824505120db414d8e991b5a43d43b091ff051637741658cd2810b161c15286db0db21a8431786230c223ea45b68d11084a0f8c122846505962b8203ec0bb0c5e188c6b0407b88ea1a7c02686471dfa1a7403d80b51aa101ee23a82c91cfe0b8c152869f009a191c77e895505f21b6c36c815b006a20243e887e300f63ea43ee8e1507c602142128465059603241b6832680f71a84580824515a60c4c1c28c98805f01fc34f804d08ea191c77e895500f60be434e86a11d5e00bc03e8b011aa235a46b2838b0d46218c5698809021e0e346828a5b1bf20ddc8d9407d8d3e013434e807d016b24346a9407d8d3e01344aa84750d42056c01a8809101e1f4438587dd010a02d403e8189160502d623a860702b600d440487d10b4209047d483e30fc60b0456a838b15fd021668484b91a0d01f67e4838d0af900be23a869f009a1b6c34e86d90d4200bc317858b0c4635845b6815b006a20243e887e307163ea43ee8eab15c20f8c688824105820dc424b882f03ad00be23a8eaf0d3e013434e86a1160202ec0ad803510121f44087838d010a02d401780d11fde01f2068cd0b0c52343205ac15b08ea1a84580838b06963abc17282591d3100be061802f01923772042c69f009a1a84580838d010a14f403e408589a6298a017cbd91b5a20340178e7f235e0194237808480fb1a7434f804d017601f424d80b481770af46ac40b58d42) (ReplayFast.packedGroup 6 0x1cc022847500ee010c01e8041160224cc27e8eb5003e01149d3913f05f246643744041807a01cc0198472807b007c1bd4033800a057414b802f800a039c0178047003e011403980331d66123c81f4033808600c68c984d90c6500be002802f06c21a34075402f800a007c01780e7008a01cc01887890382035a018d247160500be0028073003e011403b84bd177a11d427886c310121f8c021802f160626cc1c6855f14c6297453582a5268900be25e804301ce1e240e0855f054a00bc580838d091e2932017c4f114d2123c50f401f800a4f14021400582b60012009c01514e9003600092f50ba5001604e8375000a0ed41ba800d005e00141be929d00260efc8928807215e01cc00f8a7e805f03cc23a80130a6208441899255072243f4873401380260014616401f80020c6c30b84510dfe000e001801f1795000e1bf8002803f0e14034400380d24a0c0018c0f05d2305a00ec863100e42bc3518e9709724d741cb80d28007305c0018305008a014200dc5ed00e5005e2458072800f0fa40394003808a27c41c68af88003000400e867f0cf6001c001828d0bb5000e01880730002005c36c86670db61a7434d869f00063a4477e8ec31dba117432c8398800f0a8400e4001803a1b6c36c8073008205ec0b882a10002380c0eb8417006237fa000c041003a007c36c801700020df41b8828d05b60ae40b8816b02f6052400d80330d361a840038e591d7a388474981971d9a20947e8924a803f0a5400e4001803a01040b8817b003601cc01980170d3a1a6c1508001003e001c779901f11a5007e36d8ded1c06160c01740018036007402081710db6000491281b706fa0dc40198017007a37b46fb8de9003e0aec1de8df3104a37ea01ec01b003a01040b886db000248940db837d06e205ec019884b003e001c00b8ebd00aa0aec4128ea880030074020817102f6006c01986db037a01240258001007a001c73c403d803a01040b8801b0db606f4019803d02f6012434d86a1048a0dc41be89d5162e0684412800700a9000600b8ded1bee0b1c000404980e6007434e869b0d3e1a845678ac505520fa49268dfe8083006c0398033003a005c36d869d0d361a7c36c86a1052a1bf417a82e1112601941928ded1bee0b1c150828d0082075c13a88d2803700cc00e80170d361a7c36c86a1019605d414a816d00da1bf400d804905420b84020819100960bbc15840418db2005c17086db0d3a1a6c0eb8ded1bee37fc000859d058e2b3a019c01d002e1b6c34f86d90d42013401981eb02ea0a54020805902da1bf415082e11bba3b0c73f81d7058e016a02cc69f009a007402f869d0d42058c28780631a3e26945b18bb901fa057c3a393128083188402089c307220074019829502ea032c03686fd00320a84146805902ce11d400b8ddd1d8639fc74c80ad1c4d016600e80170cf61a0c1a581630e2a0d9a020c05909d232bc274801d00660a540ba80170db20104a5f82e105b611fc1778e0080c71a7434f86a10a1e0e6a02cc6210a72016423a882080b3005c36c801d00660a5406581db15ae0b6c0ba869f009a1a7435080631496143c03382a100b1019e026892f09ea2b1a031c0170db2007401982950196076c56b82db02ea1a7c026869d0d42018c75e8e791d520aec1508ad10a1e3bca031c0330aee018a02dc92f158e03f453d4055802e3b3475e83bd1cb100ce23a8055000e00cc29c869f009a188400e882100b605ec1508ef280b7007436d869f0d420bd407b4055803a1b6c36c805502e211d415081d680ab01cc00e80170db61a7c36c86a10dfa0a5417a820300ca37dc0008ded0542075c2f8893e8067016c019869f003a1b6c33d86a10d02018c02a82f480cb007434f86a102e2049202dc0330d3e007434e80730126018c02d924d1db1018e00e869b0d3e05ec284405b8d3e1a743508eef18020fa45b8405582d6139a019c6db0afd00c600e869d0d3e4932011c41100e5007600e8073083e00740398031002e1b6480f8667082207dc6ce401d803a00cc6d2401d803a005c34e869f004e00cc75e8ed907fa20e41e984e5088e376440992271c42380c0118e788067136400e4027882a01ca011c2c703f90076011801d1afe00cc26f8da4804701cc00b8031203e1b64333801d004600cc20a81f709be3b62011c07303ee105470e401d8062005c80f85f90ca63a4400e8027004607446d481371dc9009e0188653002e365409b8eb880471a7c36c86db002e00c480f85f91d22199c0fb845d0d3a1a6c00e81fb009a456c1e5807300b6194c20a8da91b421124236809b014602ac0408431004614ec681401d802e00c436c8667203e456c00e802703ee367476d846d03a20154059828f1d1d015634f86a1029205340938dfe806719ec34084e9006604b427340338db613a42bd869b0d3e00cc6bf80071af605944054033883e01ca018c073006200cc00b869d0d3601546c780631b3a01941518d8b0c0a16ec38b88391aed019634e869f00aa018c6ce83d3244d018e02a84131b5a0a5c02a84131b5a1a7434d86050b9236c423785bb082236940198d8f0d3e362c26f80c51afe07440e18da91b0e15dc8764055806200cc34e869f082a108402a8e991d1e0ff441c881703ee111c6e48e651d3a196449f405580aa0a5c03240558062107c20a8033002e)))) (q (q (ReplayFast.packedGroup 6 0xb410e4089805a25ba043c02d193d020e0168c9a80ff1b34002407d805a2aa2039c02d191101b60168ca680b700b46464059805a2dba02ac02d179d0046016801080a300b46e3404f805a223c57840478702001201dc51709c6038c0f9403186e60012012c025005b0dfc0024027800e133200fc6010009007615681be80370e7403985ca802b005400d807d00e6015200dc07d00e63d2a00ac07f004e3aea009c005247a2a9c1c28c9304ba477442a80470d720f641ff9405009e0c3a008c1a5043900362fd8005800a0032007c0dd26b9001619c8051000a005419c86d10082016a002c0110026007c0188005008e0072002c0050022004c018801c800b001400f802d0022006c007401f8672016a00ec3bf091a007a00ac0130106007c026803b00390036022805880130114004805b002a0144004c38100121e8c2fd808680130a4c004800d07d900261c080450d6614040049317128e04c2006c49d0a0214cc1ac84a109f200243598381008a4e84149837f0112139c8c388c90ef6048405b80bd016202fc00a93dd064e01b4864940b001a09ec2fd82a28113140425086b32886501a043c5012082395c14986b3028e002602283730012016a041c04506fe00c4028405f80be04aa040c06900b901fe7a9889f1e690046022801080e7104c039407b89e601ca03cc4eb00e501de2858e9a80eb142c89b40038a46000a035c52b000501a6252800280cb1b4c001406380de109a008c0110039018690183aa80bf1664091405980b20044581405980a2017c0188064807f0114368803e809b0134219803588a600d2026c37f006900fe0218402807b180c01a40398da200e4089400180023fea01ac045002100862ae80028023017c008805a8027011402f401186363be4008801300b200848d2808f078601d2010c011002601640bb803100420dd4a338215007e0494031401387e20084026817700d20c6c30b86670c4205dc2ee83f1000a0a943c9800e802300841f883b70c2e0df40ce85091016004c0cc8011008200cc02683fd006a00f40d981ad0dfa1cb201ac31b210201cc1db82b90f2e3e6c14a8f4900c21f32009c37506fa0084405850906360fc401f812500263f8c1e980f880270dd4039800507d200d41c68012804301ac0bb85f90636185c3338077004202a203bc31b0c2e11fc333406b84ca1e6a034c2970f3500160028c2a80bf001417b405b800a0932028c00504ad013600281fa807f00144494035800a2d12016c0051881007e0028bfc803b001461e4013800a28f2007cc39000b007400280ff00a210ca002c051001e00140228012803b0cbc002802d0012001600280a100b600fc00280a1006a0e1400790da800b001400e803506fa2a92002c05f0696001200ec07700be0d2c01a832b0d4e0134022838b070a1b1c403878706a611d475a839f003a007c81f405f806a41dc08f4035806a017c022800f170d017e050832f006b0114026803500be03fc75a403580be03fc022902700d2017c01a804516062c04035807789e201ca035d125100e42bc35180ff008a12e474b82f9072249542f54069808a00d4033cb0300cb021457d405f808a003c57e405b801e0272028c37d007f0db40024035808a01340078afd0d82036a007c00f00b6005409a800f0012016a007c15b02c6017c0078f3106e203ea007c00f007e0232007c05f006a202422187d102c6003c1d783eb027e08b4336833d06d20b3a007c051007e016c03283b7006a201c8578163009a0ae4044803110ba2fe45fd889b001e2ffa032c03f02c600d440487d104823c5c5fc405f80be00fc5f7405f80a20114603805f240a00c42468c0080bf01148e34051808a058c01a88090fa201441208f1706da4a9a028c36d006a2024221807300a2000c137802480a3016c01f8051011100fe039805f02b600d4404816300b6019c034801500ca30141f4803e80d3019c8e1805e80cf017c1c6815b006a20243f1858900b6058c3e88f1704823ea41f182c100e63eac00489ee80cb09046bc831324b1018e150842c80bf0ba4022815b006a20243e8844f04821f8c580805b0b12058c7d483e3058246fa02ec51b0005016e1748432802300c436a86d10da61b5c001805f062635e416d801104120dbc1e485551c1a159c74d81b702e21e72008c05f0daa0c4c1708091040e017c36a831305b649bc17080911af20ae41db8543088a01740088103079248843cf808280231b4c1db83c30e6600442158e9b26e223dc02d405f86fa0a5436982d50dae1b4c36a82b9076e0f0c2c983c1050a056408180970a86064c91083650c62017c3299213012a11c4315405f83261b441db948900b711a404140518c2e014202cc61d0a5e00ca02acf2f0a1a3d1a029c48900e5006e00d814a80030004241405180021bfa025c001085101260008896808700046f340418002430a01ec0011b3d00e600082368067000436f402f80021a62002c02d005e011400286c100e600cc179825d04d100ce016804d005e090400f8045000a01cc01985f100722c0a019c02d005e0904022800500660974813804d007a1a8c35387ae807b1b04029819c80732f0c12e8ac300a60e2c4954033800a00bc12e801f008a00b401c8073160601342478afb013e3ad2016c005006600bc022802c8067001407f911f0066) (q (ReplayFast.packedGroup 5 0x6c01e800e803702c401a8002802b031c00f8003808e03ec0228009002a032c0014015814a019a001c0a50005004e00480248007000c0228066801f02145814003870a000c018805880070e1400780a5000601b4042805a801f0024012800f0f5601ec0048025014a052443b9017000e004c04283be8027002419c87fb00d6004a007c0a5067202c41c28339016e02cc0648755215e003c312935d00ca01a4035853900ba109459293ad00a9000e0238045016e028426c80090006005400d91330062025401f801d0052008429b8c3a8053001402284a70952039405c802a8043000c00a80a100361b444678045036e0024946803b1ff5006e0048005122a02bc03180110006028401880450da20254054804309aa00e41519227018635b200ac0050036005400880c500e200c404a80ba803701c40188095004202a200ac0a1000601143688015001201c4001911100e9005629b80290065000e0228003052a1bf414d801b05b202c2001c0a10776135c26c802d00060f6c1ae4003802a000a016c031012a01c4054401b8da2028401b804909b2359c714401780a6024c00b80728033011400c862f160100661c2862f0c5218840438339015602c2008c00d00de05e4008809f01150046037809f00120064008806f07fa05e433e80a3018a006c016401180de1364037817901460114008853700d606a40d88077002a0a6c14a8f090161004603781790146102c00881d5034e02bc056804b0102117c0188045012e02a403a802f0ba219a41df80c90166015c3b580a68097011404e843e8023011400880a310b6020400a86fd0375004600480a300224a3442d8081002205b400a4019806201bc0bc8019000a018426c8e28803301bc04f803100de05e406280a300a200242c680c7012e193426b840b0bb6502c142804b01aa0064606401b8036121ca4c402d808200b2065c0fd004902768d980b080a70214029809081130e1404440518ff20142017c0ef01da00ba027c04f160d01be04b809c803b007c128801c805b01140584013805a004a002c06f0009032601692a680af00b402b40c781c20012038c07100090316016920280c700b40318004818700b424c40c1805a0442005c00b000902fe2b58004813300b404c4061805a018400240bd805a0e4a05dc02d050d02e6016813c816f00b48df40b5805a4032059c02d1f8502c601685ea815b00b47e340ab8ec60012054c02d04e1029e01688cc814b511400240a3805a4f32050d0dd0009027e2828004813b1b3c002409b8d96001204bc6b1000902563578004812700b462d4091805a3182047c02d1421023601683ac8117) (ReplayFast.packedGroup 3 0x2c04280bc8043002400980470131004e00980150036000407e80270169007e00089d300822e1a002c01b0002001400a80b4803b0e140004005801200940038d710fae1d9c80b801d010a001200ec0470111006e01e80470002004c03d8079001e006c0448005808e00144ab401b802601ec2ee8015008e256400c86a9000e161c6b884390f9d003e023895c8003006c0068aff0012000400786e10036011c0188015007a24cc027807b167e2d0c0118272800302c400786e10062013c00d828f00fe0234835829720ba089c1508f410c5a003404d82b910361d648d882a700320004849400f801e2bec00280a6801f))) (q (ReplayFast.packedGroup 2 0xf40008007070a0e2c1c6807d0082023a003c005007a00546148009000e001400d803d0bba00042c3801d004a0fbc0484007800a00f40074005803600f403f85bb000a1b8400c8013000e002400a804707fa017c323909a800f0084009800500fe0a8400d862d002a000400f86e10062011c003838b04e6) (q (ReplayFast.packedGroup 1 0x2402381188007001c3298003001a001600280c0800f001400380bf000600340414007802e00d40584005800a01340014005800a01fc150801b0c5a) (ReplayFast.packedGroup 0 0x1140008385016e001400880030162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40115 : (runProg 6 (evenMask 217) (s40115,get4 s40115 0) p40115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h29 h30 h40 h64 h84 h92 h93 h99 h100 h104 h107 h117 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40115 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,Z7226,(R u1 Z4 1)⟩,⟨Z788,(R Z4979 u100 100),Z788,Z788⟩,⟨(R Z1761 u100 100),(R (R Z5544 u29 29) u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2707 84),Z6148,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z267,(R Z4300 u117 117),Z7708,Z267⟩,⟨(R u84 Z952 84),Z5216,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2023 71),Z5631,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6396,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,Z4727,Z462,Z462⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z5336 u29 29) u93 93) u117 117),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u107 Z2271 107),Z5741,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩,⟨⟨Z606,Z4849,Z606,Z606⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5428 u29 29) u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5964,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3564,Z6926,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,Z7303,(R u65 Z29 65)⟩,⟨Z809,(R (R Z4998 u100 100) u117 117),Z809,Z809⟩,⟨(R u40 Z1837 40),(R (R Z5570 u29 29) u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2825,Z6218,Z2825,Z2825⟩⟩,⟨⟨Z298,(R (R Z4383 u29 29) u93 93),Z7842,Z298⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5235 u100 100),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u121 Z2117 121),(R Z5648 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6450,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z487,(R (R Z4770 u29 29) u93 93),Z487,Z487⟩,⟨(R u84 Z1226 84),(R Z5357 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2346,(R Z5779 u117 117),Z2346,Z2346⟩,⟨Z3373,Z6753,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4891,Z657,Z657⟩,⟨Z1586,Z5458,Z1586,Z1586⟩,⟨(R (R Z2582 u54 54) u58 58),Z6006,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3670,Z7036,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4081,Z7384,(R u1 Z45 1)⟩,⟨Z864,Z5030,Z864,Z864⟩,⟨(R Z1921 u117 117),(R (R Z5586 u29 29) u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2860,Z6284,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4419 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1081 30),Z5270,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2171,(R Z5671 u100 100),Z2171,Z2171⟩,⟨Z3071,Z6524,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z529 107),Z4796,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u92 Z1316 92),Z5377,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2423 u43 43),(R Z5834 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,Z6852,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4938 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1637 92),(R Z5505 u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2634 u35 35),Z6042,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3754,Z7060,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z156,(R Z4239 u117 117),Z7542,Z156⟩,⟨(R u84 Z905 84),Z5050,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1973 u104 104),Z5605,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2911,Z6344,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z418 65),Z4528,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1128 u94 94),Z5311,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R Z5704 u100 100) u117 117),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3211,Z6628,Z3211,Z3211⟩⟩,⟨⟨Z573,(R (R Z4825 u29 29) u93 93),Z573,Z573⟩,⟨(R u92 Z1377 92),Z5406,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2441,Z5861,Z2441,Z2441⟩,⟨Z3500,Z6889,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),Z4960,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5525 u29 29) u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6098,Z2668,Z2668⟩,⟨Z3801,Z7146,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,Z7234,(R u1 Z10 1)⟩,⟨Z796,Z4984,Z796,Z796⟩,⟨(R u107 (R u99 Z1802 99) 107),(R (R Z5549 u29 29) u93 93),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2735,Z6168,Z2735,Z2735⟩⟩,⟨⟨Z272,(R (R Z4315 u29 29) u93 93),Z7772,Z272⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5222 u29 29) u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u40 Z2041 40),Z5635,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2956 121),Z6406,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,(R (R Z4737 u29 29) u93 93),Z472,Z472⟩,⟨Z1210,(R Z5340 u100 100),Z1210,Z1210⟩,⟨(R Z2294 u100 100),Z5746,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3328,Z6732,Z3328,Z3328⟩⟩,⟨⟨(R Z625 u29 29),Z4861,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5432,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2512 57),Z5972,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z6937,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3988,Z7328,(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z5004,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R (R Z5574 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2830,Z6228,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4396 u29 29) u93 93),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1046 u23 23),Z5244,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5653 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3029 57),Z6478,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z491,Z4777,Z491,Z491⟩,⟨Z1235,(R Z5361 u100 100),Z1235,Z1235⟩,⟨(R u126 Z2382 126),(R Z5783 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,Z6766,Z3380,Z3380⟩⟩,⟨⟨Z682,(R Z4899 u117 117),Z682,Z682⟩,⟨Z1598,Z5487,Z1598,Z1598⟩,⟨Z2590,Z6018,Z2590,Z2590⟩,⟨Z3696,Z7041,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,Z7442,(R u65 Z65 65)⟩,⟨(R Z886 u20 20),Z5036,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 Z1925 40),(R Z5591 u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2873 u117 117),Z6294,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4437,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨Z2180,(R (R Z5689 u100 100) u117 117),Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6572,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4800,Z546,Z546⟩,⟨(R Z1339 u94 94),Z5391,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2428 107),Z5840,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3441,Z6859,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4942,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5511 u29 29) u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u99 Z2645 99),Z6050,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3760,Z7070,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4248,Z7597,(R (R Z166 u8 8) u20 20)⟩,⟨Z909,Z5054,Z909,Z909⟩,⟨Z1977,Z5611,Z1977,Z1977⟩,⟨(R (R Z2929 u104 104) u128 128),Z6354,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4548,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5321,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z5712,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z6666,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z578 92),Z4832,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1421 92),Z5411,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2454,(R Z5865 u117 117),Z2454,Z2454⟩,⟨Z3506,Z6895,Z3506,Z3506⟩⟩,⟨⟨Z754,(R (R Z4966 u29 29) u93 93),Z754,Z754⟩,⟨Z1726,(R (R (R Z5529 u29 29) u93 93) u100 100),Z1726,Z1726⟩,⟨Z2674,Z6110,Z2674,Z2674⟩,⟨Z3818,Z7173,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7261,(R u1 Z16 1)⟩,⟨Z800,Z4988,Z800,Z800⟩,⟨(R u40 Z1829 40),(R (R Z5561 u29 29) u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6180,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4347,Z7792,Z290⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5227 u29 29) u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u40 (R Z2052 u8 8) 40),(R Z5639 u117 117),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R u121 Z2960 121),Z6428,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z479,Z4744,Z479,Z479⟩,⟨Z1217,Z5346,Z1217,Z1217⟩,⟨(R (R Z2319 u46 46) u61 61),Z5751,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z6742,Z3341,Z3341⟩⟩,⟨⟨(R Z646 u93 93),Z4865,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1553,(R Z5439 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z5980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z6980,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,Z7339,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z5009,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R (R Z5578 u29 29) u93 93),Z1893,Z1893⟩,⟨Z2837,Z6240,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4404 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),(R Z5251 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2138,(R Z5661 u100 100),Z2138,Z2138⟩,⟨(R u121 Z3046 121),Z6488,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z505,Z4784,Z505,Z505⟩,⟨(R u121 Z1271 121),Z5366,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2390 126),Z5817,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6773,Z3386,Z3386⟩⟩,⟨⟨Z693,Z4922,Z693,Z693⟩,⟨(R Z1603 u93 93),Z5494,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2607,Z6026,Z2607,Z2607⟩,⟨Z3712,Z7049,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4199 u29 29) u93 93),Z7466,(R u65 Z69 65)⟩,⟨(R u84 Z894 84),Z5042,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5595 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2877 u117 117),Z6306,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4456 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z2187,(R Z5695 u100 100),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6592,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z551,(R (R Z4813 u29 29) u93 93),Z551,Z551⟩,⟨(R Z1364 u28 28),Z5396,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2432 107),(R Z5853 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3449,Z6879,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),Z4947,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1680 u35 35),(R (R Z5516 u29 29) u93 93),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u99 Z2651 99),Z6058,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3776,Z7078,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4267 u100 100),Z7641,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5196 u100 100),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u7 Z1992 7),Z5615,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6366,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4679 u117 117),Z436,Z436⟩,⟨(R u71 Z1172 71),(R (R Z5327 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z5725,Z2256,Z2256⟩,⟨(R Z3260 u128 128),Z6692,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4838 u100 100),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u40 Z2472 40),(R Z5869 u117 117),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3522,Z6900,Z3522,Z3522⟩⟩,⟨⟨Z774,(R (R Z4971 u29 29) u93 93),Z774,Z774⟩,⟨Z1744,(R (R Z5534 u29 29) u93 93),Z1744,Z1744⟩,⟨Z2683,Z6120,Z2683,Z2683⟩,⟨Z3823,Z7182,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7292,(R u65 Z21 65)⟩,⟨Z805,(R Z4992 u100 100),Z805,Z805⟩,⟨Z1833,(R (R Z5565 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u126 Z2815 126),Z6192,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z294,(R (R (R Z4376 u29 29) u93 93) u100 100),Z7813,Z294⟩,⟨(R u84 Z1012 84),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2083,(R Z5643 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6442,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z483,Z4748,Z483,Z483⟩,⟨Z1222,Z5351,Z1222,Z1222⟩,⟨Z2336,Z5772,Z2336,Z2336⟩,⟨Z3355,Z6748,Z3355,Z3355⟩⟩,⟨⟨Z652,Z4883,Z652,Z652⟩,⟨(R (R Z1574 u23 23) u29 29),(R Z5448 u100 100),(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨Z2560,Z5994,Z2560,Z2560⟩,⟨Z3632,Z7007,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4068 u29 29) u93 93),Z7351,(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z5016,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1899,Z1899⟩,⟨Z2856,Z6260,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4411 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,Z5260,Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5667 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z6510,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4789,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨Z2401,(R Z5828 u117 117),Z2401,Z2401⟩,⟨Z3417,Z6816,Z3417,Z3417⟩⟩,⟨⟨(R Z702 u94 94),Z4926,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u30 Z1608 30),Z5498,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2612,Z6034,Z2612,Z2612⟩,⟨Z3737,Z7055,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4208 u100 100),Z7520,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),Z5046,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1968,Z5600,Z1968,Z1968⟩,⟨(R u40 Z2888 40),Z6334,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4492 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),Z5306,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z5699 u100 100),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u126 Z3204 126),Z6614,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z561,(R (R Z4820 u29 29) u93 93),Z561,Z561⟩,⟨(R u92 Z1370 92),Z5401,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2437,(R Z5857 u117 117),Z2437,Z2437⟩,⟨Z3488,Z6885,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4952 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z5520 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2659 99),Z6086,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3784,Z7124,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4284,Z7683,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),Z5206,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2018 71),Z5627,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6386,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4700,Z453,Z453⟩,⟨Z1182,(R (R Z5332 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2260,Z5733,Z2260,Z2260⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩,⟨⟨(R u92 Z591 92),(R (R Z4845 u100 100) u117 117),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5424 u29 29) u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2493,Z5956,Z2493,Z2493⟩,⟨Z3547,Z6919,Z3547,Z3547⟩⟩,⟨⟨(R Z782 u8 8),(R (R (R Z4975 u29 29) u93 93) u117 117),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1757,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1757,Z1757⟩,⟨(R u84 Z2699 84),Z6128,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3829,Z7216,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,Z7227,(R u1 Z5 1)⟩,⟨Z791,Z4980,Z791,Z791⟩,⟨(R Z1762 u100 100),(R (R Z5545 u29 29) u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2710 84),Z6154,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z268 u8 8),Z4303,Z7728,(R Z268 u8 8)⟩,⟨(R Z969 u67 67),(R Z5218 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u40 Z2031 40),Z5632,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z2953 121),Z6398,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,Z4734,Z467,Z467⟩,⟨(R (R Z1206 u8 8) u23 23),(R (R Z5337 u29 29) u93 93),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u107 Z2272 107),Z5742,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3324,Z6714,Z3324,Z3324⟩⟩,⟨⟨(R Z620 u29 29),Z4853,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u92 Z1443 92),(R (R Z5429 u29 29) u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5966,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3568,Z6928,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,Z7321,(R u65 Z30 65)⟩,⟨Z810,(R Z4999 u100 100),Z810,Z810⟩,⟨Z1838,(R (R Z5571 u29 29) u93 93),Z1838,Z1838⟩,⟨Z2826,Z6220,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4384 u29 29) u93 93),Z7851,(R u7 Z308 7)⟩,⟨(R u84 Z1019 84),Z5236,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2119 121),(R Z5649 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z6452,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z488,Z4771,Z488,Z488⟩,⟨(R u84 Z1227 84),(R Z5358 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2347,Z5780,Z2347,Z2347⟩,⟨Z3375,Z6758,Z3375,Z3375⟩⟩,⟨⟨Z663,Z4892,Z663,Z663⟩,⟨Z1588,(R Z5460 u117 117),Z1588,Z1588⟩,⟨(R (R Z2585 u54 54) u58 58),Z6008,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3672,Z7037,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,Z7387,(R u65 Z62 65)⟩,⟨Z873,Z5033,Z873,Z873⟩,⟨(R Z1922 u117 117),(R Z5587 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2868,Z6286,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4420 u29 29) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1082,Z5274,Z1082,Z1082⟩,⟨Z2173,(R Z5682 u100 100),Z2173,Z2173⟩,⟨(R (R Z3092 u58 58) u64 64),Z6526,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4797,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u92 Z1317 92),Z5379,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2425,Z5836,Z2425,Z2425⟩,⟨Z3428,Z6854,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z4939,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1638 92),Z5507,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2635,Z6044,Z2635,Z2635⟩,⟨Z3755,Z7062,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4240 u117 117),Z7562,(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z906 84),(R Z5051 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1974 u104 104),Z5606,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6348,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4532,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R (R Z5313 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5705 u100 100),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3231,Z6660,Z3231,Z3231⟩⟩,⟨⟨Z574,(R Z4826 u100 100),Z574,Z574⟩,⟨Z1378,Z5407,Z1378,Z1378⟩,⟨(R u107 Z2444 107),Z5862,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3501,Z6890,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),Z4961,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1712,Z1712⟩,⟨Z2669,Z6100,Z2669,Z2669⟩,⟨Z3803,Z7148,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,Z7237,(R u1 Z12 1)⟩,⟨Z797,Z4985,Z797,Z797⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5550 u29 29) u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6172,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R (R Z4316 u29 29) u93 93),Z7774,Z287⟩,⟨(R u84 Z1003 84),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u40 Z2042 40),Z5636,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2957 121),Z6408,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4738,Z473,Z473⟩,⟨Z1212,Z5341,Z1212,Z1212⟩,⟨Z2295,(R Z5747 u117 117),Z2295,Z2295⟩,⟨Z3335,Z6733,Z3335,Z3335⟩⟩,⟨⟨Z626,Z4862,Z626,Z626⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5433,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2518 57),Z5974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z6940,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z3996 u29 29) u93 93),Z7332,(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z823 1),Z5006,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1883,(R (R Z5575 u29 29) u93 93),Z1883,Z1883⟩,⟨Z2831,Z6232,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4399 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1047 u23 23) u29 29),Z5245,(R (R Z1047 u23 23) u29 29),(R (R Z1047 u23 23) u29 29)⟩,⟨(R u121 Z2126 121),(R Z5655 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z6480,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z492,Z4781,Z492,Z492⟩,⟨(R u57 Z1239 57),(R Z5362 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2384 126),(R Z5785 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z6767,Z3382,Z3382⟩⟩,⟨⟨Z683,Z4901,Z683,Z683⟩,⟨(R Z1600 u93 93),Z5488,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2593,Z6020,Z2593,Z2593⟩,⟨Z3707,Z7042,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4112,Z7457,(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z5037,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1928 40),(R Z5592 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2874 u117 117),Z6296,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4448,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z5297,Z1105,Z1105⟩,⟨Z2183,(R Z5690 u100 100),Z2183,Z2183⟩,⟨(R u92 Z3106 92),Z6580,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z547,(R Z4801 u100 100),Z547,Z547⟩,⟨Z1341,Z5392,Z1341,Z1341⟩,⟨Z2429,Z5841,Z2429,Z2429⟩,⟨Z3443,Z6860,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4944,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5513 u29 29) u93 93),Z1659,Z1659⟩,⟨Z2646,Z6052,Z2646,Z2646⟩,⟨Z3762,Z7071,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4259 u29 29) u93 93),Z7601,(R u84 Z181 84)⟩,⟨Z910,Z5055,Z910,Z910⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5612,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6356,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5323 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R Z5713 u117 117),Z2253,Z2253⟩,⟨Z3257,Z6668,Z3257,Z3257⟩⟩,⟨⟨(R u92 Z580 92),(R Z4834 u117 117),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5415,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u40 Z2459 40),Z5866,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3517,Z6897,Z3517,Z3517⟩⟩,⟨⟨Z758,(R (R (R Z4967 u29 29) u93 93) u100 100),Z758,Z758⟩,⟨Z1729,(R (R (R Z5530 u29 29) u93 93) u100 100),Z1729,Z1729⟩,⟨Z2677,Z6112,Z2677,Z2677⟩,⟨Z3820,Z7175,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7263,(R u1 Z17 1)⟩,⟨Z802,Z4989,Z802,Z802⟩,⟨(R u40 Z1830 40),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u126 Z2809 126),Z6184,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z291,Z4367,Z7793,Z291⟩,⟨(R u84 Z1008 84),(R (R Z5228 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5640,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u121 Z2961 121),Z6434,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z480,Z4745,Z480,Z480⟩,⟨(R u84 Z1219 84),Z5347,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5767,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z6744,Z3351,Z3351⟩⟩,⟨⟨(R Z649 u93 93),Z4866,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1560,Z5440,Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z5984,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z6990,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,Z7345,(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z5010,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R (R Z5579 u29 29) u93 93),Z1894,Z1894⟩,⟨(R Z2848 u23 23),Z6244,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5256 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2140,(R Z5662 u100 100),Z2140,Z2140⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6492,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z514,(R (R Z4785 u29 29) u93 93),Z514,Z514⟩,⟨(R u121 Z1276 121),Z5367,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),Z5818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z6775,Z3388,Z3388⟩⟩,⟨⟨Z696,(R (R Z4923 u29 29) u93 93),Z696,Z696⟩,⟨Z1604,(R Z5495 u117 117),Z1604,Z1604⟩,⟨Z2608,Z6028,Z2608,Z2608⟩,⟨Z3713,Z7050,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4200 u29 29) u93 93),Z7484,(R u65 Z70 65)⟩,⟨Z895,(R Z5043 u117 117),Z895,Z895⟩,⟨Z1956,(R Z5596 u100 100),Z1956,Z1956⟩,⟨Z2878,Z6308,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4467,Z387,Z387⟩,⟨Z1115,(R Z5303 u117 117),Z1115,Z1115⟩,⟨Z2188,(R Z5696 u100 100),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6594,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z553,(R (R (R Z4814 u29 29) u93 93) u100 100),Z553,Z553⟩,⟨(R Z1365 u28 28),Z5397,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2433 107),Z5854,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3469,Z6881,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z4949,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2655 99),Z6060,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3778,Z7079,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4268 u100 100),Z7652,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z940 u20 20) u23 23),Z5197,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1993 7),Z5616,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6368,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4684,Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R (R Z5328 u29 29) u93 93) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,(R Z5728 u117 117),Z2257,Z2257⟩,⟨(R Z3261 u128 128),Z6694,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u92 Z588 92),(R Z4839 u100 100),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5420 u29 29) u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5871 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,Z6904,Z3524,Z3524⟩⟩,⟨⟨Z777,(R (R Z4972 u29 29) u93 93),Z777,Z777⟩,⟨Z1746,(R (R Z5535 u29 29) u93 93),Z1746,Z1746⟩,⟨(R Z2689 u20 20),Z6122,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3824,Z7187,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7295,(R u65 Z22 65)⟩,⟨Z806,(R Z4995 u100 100),Z806,Z806⟩,⟨Z1834,(R (R Z5566 u29 29) u93 93),Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z6200,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z295,(R (R Z4377 u29 29) u93 93),Z7814,Z295⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5232 u29 29) u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u57 Z2089 57),Z5644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6444,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z484,Z4749,Z484,Z484⟩,⟨Z1223,(R Z5352 u100 100),Z1223,Z1223⟩,⟨Z2342,Z5776,Z2342,Z2342⟩,⟨Z3357,Z6750,Z3357,Z3357⟩⟩,⟨⟨Z653,Z4887,Z653,Z653⟩,⟨(R (R Z1577 u23 23) u29 29),(R Z5449 u100 100),(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,⟨Z2570,Z5996,Z2570,Z2570⟩,⟨Z3635,Z7012,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4069,Z7373,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z5018,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1908,Z1908⟩,⟨Z2857,Z6264,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4412 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5668 u100 100) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6512,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4792,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u30 Z1293 30),Z5372,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2404,Z5829,Z2404,Z2404⟩,⟨Z3422,Z6827,Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),Z4934,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u30 Z1609 30),(R Z5499 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2613,Z6036,Z2613,Z2613⟩,⟨Z3738,Z7056,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4221,Z7531,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z5047 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨(R u40 Z2897 40),Z6338,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4496 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1124 u94 94),(R Z5307 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2222 107),(R Z5700 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3205 126),Z6618,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z564,(R (R (R Z4822 u29 29) u93 93) u117 117),Z564,Z564⟩,⟨(R u92 Z1372 92),Z5402,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u107 Z2438 107),(R Z5858 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3489,Z6886,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z740 71),Z4953,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5521 u29 29) u93 93) u100 100),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2661,Z6092,Z2661,Z2661⟩,⟨Z3786,Z7137,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4288,Z7697,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),Z5207,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2019 71),(R Z5628 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6390,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z454,(R Z4709 u117 117),Z454,Z454⟩,⟨Z1197,(R (R Z5333 u29 29) u93 93),Z1197,Z1197⟩,⟨Z2261,Z5736,Z2261,Z2261⟩,⟨Z3319,Z6708,Z3319,Z3319⟩⟩,⟨⟨(R u92 Z592 92),(R Z4846 u100 100),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5425 u29 29) u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5958,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3548,Z6920,Z3548,Z3548⟩⟩,⟨⟨(R Z783 u8 8),(R (R Z4976 u29 29) u93 93),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1758,(R (R Z5539 u29 29) u93 93),Z1758,Z1758⟩,⟨(R u84 Z2701 84),Z6134,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3830,Z7219,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,Z7230,(R u1 Z6 1)⟩,⟨Z794,Z4981,Z794,Z794⟩,⟨Z1763,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1763,Z1763⟩,⟨(R Z2713 u100 100),Z6162,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z269 u8 8),Z4304,Z7729,(R Z269 u8 8)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5220,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u40 Z2035 40),Z5633,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2954 121),Z6400,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z469,Z4735,Z469,Z469⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5338 u29 29) u93 93),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u107 Z2274 107),(R Z5743 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3325,Z6715,Z3325,Z3325⟩⟩,⟨⟨Z621,(R Z4855 u117 117),Z621,Z621⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5430 u29 29) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2507,Z5968,Z2507,Z2507⟩,⟨Z3570,Z6931,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,Z7324,(R u65 Z31 65)⟩,⟨Z811,(R Z5000 u100 100),Z811,Z811⟩,⟨Z1871,(R (R Z5572 u29 29) u93 93),Z1871,Z1871⟩,⟨Z2827,Z6224,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4391 u29 29) u93 93),Z7852,(R u7 Z310 7)⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5650,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3020 57),Z6460,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z489,(R Z4772 u100 100),Z489,Z489⟩,⟨Z1228,(R (R Z5359 u100 100) u117 117),Z1228,Z1228⟩,⟨(R u126 Z2377 126),Z5781,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z6762,Z3376,Z3376⟩⟩,⟨⟨Z679,Z4893,Z679,Z679⟩,⟨Z1589,(R Z5469 u117 117),Z1589,Z1589⟩,⟨(R (R Z2586 u54 54) u58 58),Z6014,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3689,Z7039,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,Z7394,(R u65 Z63 65)⟩,⟨Z882,Z5034,Z882,Z882⟩,⟨(R Z1923 u117 117),(R Z5588 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2869,Z6288,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z361 71),(R Z4424 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1087 30),Z5275,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2175,(R Z5686 u100 100),Z2175,Z2175⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6528,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4798,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨(R Z2426 u43 43),Z5838,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3437,Z6855,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),(R Z4940 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1640,Z1640⟩,⟨(R Z2637 u35 35),Z6046,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3756,Z7064,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4243,Z7563,(R Z163 u8 8)⟩,⟨Z907,(R Z5052 u117 117),Z907,Z907⟩,⟨Z1975,Z5607,Z1975,Z1975⟩,⟨(R Z2926 u128 128),Z6350,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4533,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5314,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5706 u100 100),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6662,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z575 92),Z4828,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1384,Z5409,Z1384,Z1384⟩,⟨(R u107 Z2446 107),(R Z5863 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3503,Z6892,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R Z4962 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R (R (R Z5527 u29 29) u93 93) u100 100),Z1723,Z1723⟩,⟨Z2671,Z6104,Z2671,Z2671⟩,⟨Z3805,Z7150,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,Z7242,(R u1 Z13 1)⟩,⟨Z798,Z4986,Z798,Z798⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5559 u29 29) u93 93),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6176,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4319,Z7775,Z288⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5224 u29 29) u93 93),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u40 Z2044 40),Z5637,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2958 121),Z6416,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,(R Z4739 u100 100),Z476,Z476⟩,⟨(R u84 Z1213 84),Z5342,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,(R Z5749 u117 117),Z2310,Z2310⟩,⟨Z3337,Z6737,Z3337,Z3337⟩⟩,⟨⟨Z629,Z4863,Z629,Z629⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5437,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2535 121),Z5976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z6942,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,(R Z4004 u100 100),Z7335,Z35⟩,⟨(R u65 Z840 65),Z5007,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R (R Z5576 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2833,Z6234,Z2833,Z2833⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4400 u29 29) u93 93),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R Z1049 u23 23) u29 29),Z5246,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R u121 Z2128 121),(R Z5656 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z6484,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4782,Z493,Z493⟩,⟨(R u121 Z1265 121),Z5363,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2386 126),Z5786,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z6768,Z3384,Z3384⟩⟩,⟨⟨Z687,Z4903,Z687,Z687⟩,⟨(R Z1601 u93 93),(R Z5490 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2602,Z6022,Z2602,Z2602⟩,⟨Z3708,Z7045,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,Z7459,(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z5038 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,(R Z5593 u100 100),Z1931,Z1931⟩,⟨(R Z2875 u117 117),Z6300,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4452,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5300,Z1108,Z1108⟩,⟨Z2185,(R Z5691 u100 100),Z2185,Z2185⟩,⟨(R u92 Z3117 92),Z6586,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z548,Z4803,Z548,Z548⟩,⟨Z1358,Z5394,Z1358,Z1358⟩,⟨Z2430,Z5842,Z2430,Z2430⟩,⟨Z3445,Z6861,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z4945,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5514 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2647 99),Z6054,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3763,Z7073,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4260 u29 29) u93 93),Z7603,(R (R Z189 u67 67) u100 100)⟩,⟨Z915,(R (R Z5194 u29 29) u93 93),Z915,Z915⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5613 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2939 57),Z6358,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4645,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5325,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z5714,Z2254,Z2254⟩,⟨(R Z3258 u128 128),Z6672,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z583,Z4836,Z583,Z583⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5416,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2461,Z5867,Z2461,Z2461⟩,⟨Z3519,Z6898,Z3519,Z3519⟩⟩,⟨⟨Z770,(R (R Z4968 u29 29) u93 93),Z770,Z770⟩,⟨Z1735,(R (R (R Z5531 u29 29) u93 93) u100 100),Z1735,Z1735⟩,⟨Z2678,Z6114,Z2678,Z2678⟩,⟨Z3821,Z7176,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7270,(R u1 Z18 1)⟩,⟨Z803,Z4990,Z803,Z803⟩,⟨(R u40 Z1831 40),(R (R Z5563 u29 29) u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2812 126),Z6188,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z292,(R (R Z4371 u29 29) u93 93),Z7796,Z292⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5229 u29 29) u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z5641,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R u121 Z2962 121),Z6436,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z481,Z4746,Z481,Z481⟩,⟨(R u84 Z1220 84),Z5349,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2321 u61 61),Z5768,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z6745,Z3352,Z3352⟩⟩,⟨⟨(R Z650 u93 93),Z4867,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1563,(R Z5443 u100 100),Z1563,Z1563⟩,⟨(R u121 Z2548 121),Z5986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7001,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4060,Z7347,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z5014,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R (R Z5580 u29 29) u93 93),Z1897,Z1897⟩,⟨(R Z2849 u23 23),Z6248,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5257 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2145,(R Z5665 u100 100),Z2145,Z2145⟩,⟨(R u121 Z3055 121),Z6500,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4786,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1277 121),Z5368,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),Z5825,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z6777,Z3390,Z3390⟩⟩,⟨⟨(R Z699 u94 94),Z4924,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1605 u93 93),Z5496,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2610,Z6030,Z2610,Z2610⟩,⟨Z3733,Z7052,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4204,Z7488,(R u65 Z71 65)⟩,⟨Z897,Z5044,Z897,Z897⟩,⟨Z1957,(R Z5597 u100 100),Z1957,Z1957⟩,⟨(R u40 Z2884 40),Z6316,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4472 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,Z5304,Z1118,Z1118⟩,⟨(R u107 Z2216 107),(R Z5697 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3197 126),Z6596,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z555,(R (R Z4816 u29 29) u93 93),Z555,Z555⟩,⟨(R u92 Z1368 92),Z5398,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u107 Z2434 107),Z5855,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,Z6883,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),Z4950,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z5518 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2656 99),Z6068,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3780,Z7091,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4272,Z7658,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z942 u20 20) u23 23),Z5202,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u7 Z1997 7),Z5625,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6370,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z443,Z4688,Z443,Z443⟩,⟨(R u71 Z1175 71),(R (R Z5329 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z5731,Z2258,Z2258⟩,⟨Z3263,Z6696,Z3263,Z3263⟩⟩,⟨⟨(R u92 Z589 92),(R Z4842 u100 100),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5421 u29 29) u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2484,Z5872,Z2484,Z2484⟩,⟨Z3545,Z6905,Z3545,Z3545⟩⟩,⟨⟨(R Z779 u8 8),(R (R Z4973 u29 29) u93 93),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1755,(R (R Z5536 u29 29) u93 93),Z1755,Z1755⟩,⟨Z2693,Z6124,Z2693,Z2693⟩,⟨Z3825,Z7202,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7298,(R u65 Z23 65)⟩,⟨Z807,(R Z4996 u100 100),Z807,Z807⟩,⟨(R u40 Z1835 40),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u126 Z2818 126),Z6202,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,(R (R Z4379 u29 29) u93 93),Z7815,Z296⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5233 u29 29) u93 93),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5646,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6446,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z485,Z4750,Z485,Z485⟩,⟨Z1224,(R Z5353 u100 100),Z1224,Z1224⟩,⟨Z2344,Z5777,Z2344,Z2344⟩,⟨Z3359,Z6751,Z3359,Z3359⟩⟩,⟨⟨Z654,Z4888,Z654,Z654⟩,⟨(R Z1578 u23 23),(R Z5451 u100 100),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2576,Z5998,Z2576,Z2576⟩,⟨Z3661,Z7014,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,Z7375,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R (R Z5584 u29 29) u93 93),Z1919,Z1919⟩,⟨Z2858,Z6272,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4415 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1078 30),(R Z5264 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5669 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6518,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4793,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u30 Z1305 30),Z5375,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2411,Z5831,Z2411,Z2411⟩,⟨Z3424,Z6837,Z3424,Z3424⟩⟩,⟨⟨(R Z704 u94 94),Z4935,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1614,Z5502,Z1614,Z1614⟩,⟨Z2620,Z6038,Z2620,Z2620⟩,⟨Z3739,Z7057,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,Z7535,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),Z5048,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1971 u104 104),Z5602,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6340,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4504 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1126 u94 94),(R Z5309 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z5701 u100 100),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 Z3207 126),Z6622,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4823 u29 29) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1373 92),Z5403,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u107 Z2439 107),(R Z5859 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3491,Z6887,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z742 71),(R Z4954 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2666,Z6094,Z2666,Z2666⟩,⟨Z3789,Z7141,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4292,Z7701,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5208 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5629,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2950 121),Z6392,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z456,(R Z4716 u117 117),Z456,Z456⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5334 u29 29) u93 93),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2262,Z5738,Z2262,Z2262⟩,⟨Z3320,Z6710,Z3320,Z3320⟩⟩,⟨⟨Z594,(R Z4847 u100 100),Z594,Z594⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5426 u29 29) u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2503 u128 128),Z5960,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3550,Z6921,Z3550,Z3550⟩⟩,⟨⟨Z785,(R (R Z4977 u29 29) u93 93),Z785,Z785⟩,⟨(R Z1759 u100 100),(R (R Z5540 u29 29) u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2703,Z6136,Z2703,Z2703⟩,⟨Z3833,Z7221,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7232,(R u1 Z7 1)⟩,⟨Z795,Z4983,Z795,Z795⟩,⟨(R Z1764 u100 100),(R (R Z5548 u29 29) u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2732,Z6164,Z2732,Z2732⟩⟩,⟨⟨(R Z270 u8 8),Z4308,Z7732,(R Z270 u8 8)⟩,⟨(R u84 Z1000 84),Z5221,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u40 Z2036 40),(R Z5634 u117 117),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z2955 121),Z6404,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4736,Z470,Z470⟩,⟨(R u84 Z1209 84),(R (R Z5339 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2275 107),Z5744,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3326,Z6731,Z3326,Z3326⟩⟩,⟨⟨(R Z623 u29 29),Z4856,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2509 57),Z5970,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z6934,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3976,Z7326,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5002,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1876,Z1876⟩,⟨Z2828,Z6226,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4392 u29 29) u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1044 u23 23) u29 29),Z5241,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5651,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3022 57),Z6472,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z490,Z4774,Z490,Z490⟩,⟨Z1232,(R Z5360 u100 100),Z1232,Z1232⟩,⟨(R u126 Z2380 126),Z5782,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z6763,Z3378,Z3378⟩⟩,⟨⟨Z680,Z4895,Z680,Z680⟩,⟨Z1597,(R Z5484 u117 117),Z1597,Z1597⟩,⟨Z2589,Z6016,Z2589,Z2589⟩,⟨Z3691,Z7040,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,Z7397,(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z5035,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,(R Z5590 u100 100),Z1924,Z1924⟩,⟨(R Z2872 u117 117),Z6292,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4432,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,Z5276,Z1088,Z1088⟩,⟨Z2177,(R Z5687 u100 100),Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6532,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4799 u29 29) u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u92 Z1328 92),Z5381,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2427 u43 43),(R Z5839 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3439,Z6857,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z714 7),Z4941,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 Z1649 92),(R (R Z5510 u29 29) u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u99 Z2642 99),Z6048,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3757,Z7067,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4244,Z7566,(R (R Z164 u8 8) u20 20)⟩,⟨Z908,(R Z5053 u117 117),Z908,Z908⟩,⟨(R Z1976 u104 104),Z5610,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6352,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4544,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5315 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2238 107),Z5710,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6664,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4831,Z577,Z577⟩,⟨Z1393,Z5410,Z1393,Z1393⟩,⟨Z2451,(R Z5864 u117 117),Z2451,Z2451⟩,⟨Z3505,Z6893,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),Z4963,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),Z1724,Z1724⟩,⟨Z2672,Z6108,Z2672,Z2672⟩,⟨Z3806,Z7161,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,Z7257,(R u1 Z15 1)⟩,⟨Z799,(R Z4987 u117 117),Z799,Z799⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R Z5560 u29 29) u93 93),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6178,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4328,Z7785,Z289⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5225 u29 29) u93 93),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u40 Z2047 40),Z5638,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2959 121),Z6418,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z478,Z4741,Z478,Z478⟩,⟨(R u84 Z1215 84),Z5345,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5750,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z6739,Z3339,Z3339⟩⟩,⟨⟨Z632,(R Z4864 u117 117),Z632,Z632⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5438,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),Z5978,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6957,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,Z7337,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z5008 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1888,Z1888⟩,⟨Z2836,Z6236,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4403 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1070 u93 93),(R Z5248 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,(R Z5660 u100 100),Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z6486,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z499,Z4783,Z499,Z499⟩,⟨(R u121 Z1270 121),Z5365,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2388 126),Z5787,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z6771,Z3385,Z3385⟩⟩,⟨⟨Z689,Z4921,Z689,Z689⟩,⟨(R Z1602 u93 93),Z5493,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2605,Z6024,Z2605,Z2605⟩,⟨Z3710,Z7047,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4192,Z7464,(R u65 Z68 65)⟩,⟨(R u84 Z892 84),Z5040,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 Z1937 40),(R (R Z5594 u100 100) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2876,Z6304,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z368 71),(R Z4455 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1109,Z5301,Z1109,Z1109⟩,⟨Z2186,(R Z5693 u100 100),Z2186,Z2186⟩,⟨(R Z3118 u128 128),Z6588,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z550,Z4806,Z550,Z550⟩,⟨Z1361,Z5395,Z1361,Z1361⟩,⟨Z2431,Z5850,Z2431,Z2431⟩,⟨Z3446,Z6872,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4946,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1677 1),(R (R Z5515 u29 29) u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u99 Z2649 99),Z6056,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3775,Z7076,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4264,Z7628,(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,Z5195,Z917,Z917⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5614,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2940 57),Z6360,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4652,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z5326,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,Z5715,Z2255,Z2255⟩,⟨(R Z3259 u128 128),Z6690,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u92 Z584 92),Z4837,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1426 92),(R (R Z5418 u29 29) u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u40 Z2463 40),Z5868,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3521,Z6899,Z3521,Z3521⟩⟩,⟨⟨Z771,(R (R Z4969 u29 29) u93 93),Z771,Z771⟩,⟨Z1743,(R (R Z5532 u29 29) u93 93),Z1743,Z1743⟩,⟨Z2680,Z6116,Z2680,Z2680⟩,⟨Z3822,Z7177,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7279,(R u65 Z20 65)⟩,⟨Z804,(R Z4991 u100 100),Z804,Z804⟩,⟨Z1832,(R (R Z5564 u29 29) u93 93),Z1832,Z1832⟩,⟨(R u126 Z2813 126),Z6190,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z293,(R (R Z4372 u29 29) u93 93),Z7806,Z293⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5230 u29 29) u93 93),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z5642,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R u121 Z2963 121),Z6440,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z482,(R Z4747 u117 117),Z482,Z482⟩,⟨(R u84 Z1221 84),Z5350,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2334,(R Z5770 u117 117),Z2334,Z2334⟩,⟨Z3353,Z6747,Z3353,Z3353⟩⟩,⟨⟨(R Z651 u93 93),Z4882,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1572,(R Z5444 u100 100),Z1572,Z1572⟩,⟨(R Z2556 u117 117),Z5988,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3627,Z7005,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4067 u29 29) u93 93),Z7349,(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z5015,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1898,Z1898⟩,⟨(R Z2850 u23 23),Z6252,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5258,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2151,(R Z5666 u100 100),Z2151,Z2151⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6502,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4787 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1282 u93 93),Z5370,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2394 126),Z5827,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z6778,Z3413,Z3413⟩⟩,⟨⟨(R Z701 u94 94),(R Z4925 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨Z2611,Z6032,Z2611,Z2611⟩,⟨Z3735,Z7053,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R Z4207 u100 100),Z7510,Z87⟩,⟨Z899,Z5045,Z899,Z899⟩,⟨Z1960,Z5598,Z1960,Z1960⟩,⟨Z2885,Z6328,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z392 1),(R Z4488 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,Z5305,Z1121,Z1121⟩,⟨(R u107 (R u99 Z2217 99) 107),(R (R Z5698 u100 100) u117 117),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u126 Z3198 126),Z6600,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z557,(R (R Z4819 u29 29) u93 93),Z557,Z557⟩,⟨(R u92 Z1369 92),Z5400,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2435,Z5856,Z2435,Z2435⟩,⟨Z3472,Z6884,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z736 71),Z4951,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5519 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2658 99),Z6080,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3782,Z7103,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4276,Z7661,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z943 u23 23),Z5205,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5626,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2947 57),Z6380,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,(R Z4693 u117 117),Z452,Z452⟩,⟨Z1177,(R (R Z5330 u29 29) u93 93),Z1177,Z1177⟩,⟨Z2259,Z5732,Z2259,Z2259⟩,⟨Z3317,Z6700,Z3317,Z3317⟩⟩,⟨⟨Z590,(R Z4843 u100 100),Z590,Z590⟩,⟨(R u92 Z1432 92),(R (R Z5423 u29 29) u93 93),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2487,Z5954,Z2487,Z2487⟩,⟨Z3546,Z6906,Z3546,Z3546⟩⟩,⟨⟨(R Z780 u8 8),(R (R Z4974 u29 29) u93 93),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1756,(R (R Z5537 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u84 Z2696 84),Z6126,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3827,Z7209,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,Z7301,(R u65 Z28 65)⟩,⟨Z808,(R Z4997 u100 100),Z808,Z808⟩,⟨(R u40 Z1836 40),(R (R Z5569 u29 29) u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2821 u117 117),Z6212,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z297,(R (R Z4380 u29 29) u93 93),Z7817,Z297⟩,⟨(R u84 Z1015 84),(R (R Z5234 u29 29) u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2115 121),(R Z5647 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6448,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z486,Z4768,Z486,Z486⟩,⟨(R u84 Z1225 84),(R Z5356 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2345,Z5778,Z2345,Z2345⟩,⟨Z3372,Z6752,Z3372,Z3372⟩⟩,⟨⟨(R u30 Z655 30),Z4889,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1579 u23 23) u29 29),(R Z5453 u100 100),(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6000,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,Z7032,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u100 100),Z7376,(R u1 Z44 1)⟩,⟨Z859,Z5020,Z859,Z859⟩,⟨(R Z1920 u117 117),(R (R Z5585 u29 29) u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2859,Z6280,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4416 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,Z5267,Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5670 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6520,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4794,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5376,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2415,(R Z5832 u117 117),Z2415,Z2415⟩,⟨Z3425,Z6848,Z3425,Z3425⟩⟩,⟨⟨Z705,Z4937,Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5503 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2626,Z6040,Z2626,Z2626⟩,⟨Z3750,Z7059,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z141,Z4236,Z7537,Z141⟩,⟨(R u84 Z904 84),Z5049,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1972 u104 104),(R Z5604 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2908,Z6342,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),Z4524,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u94 94),Z5310,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R (R Z5702 u100 100) u117 117),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6626,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4824 u29 29) u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 Z1375 92),Z5405,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u107 Z2440 107),Z5860,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,Z6888,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5524 u29 29) u93 93) u100 100),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2667,Z6096,Z2667,Z2667⟩,⟨Z3800,Z7143,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z247,Z4293,Z7703,Z247⟩,⟨(R u84 Z950 84),Z5209,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5630,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2951 121),Z6394,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,Z4721,Z459,Z459⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5335 u29 29) u93 93),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u107 Z2269 107),Z5740,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,Z6712,Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4848 u100 100),Z599,Z599⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5962,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3551,Z6923,Z3551,Z3551⟩⟩,⟨⟨Z787,(R (R Z4978 u29 29) u93 93),Z787,Z787⟩,⟨(R Z1760 u100 100),(R (R Z5541 u29 29) u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u84 Z2705 84),Z6138,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3835,Z7223,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40115 ok40115)
